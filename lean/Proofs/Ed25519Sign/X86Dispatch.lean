import Proofs.Ed25519Sign.X86Stages
import Proofs.Ed25519Sign.X86Schedule

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState MemoryEffect read64_write64)
open Crypto.X86_64.FieldReplay (decodeAt loaded fetch_loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.SHA512Block.X86_64 (seedDecode seedCall seedCallAccess)
open Crypto.HMACSHA256.X86_64 (direct_call)
open Crypto.ChaCha20.X86_64 (execute)
open private mov based adr mov_effect lea_based lea_relative from Proofs.Ed25519Sign.X86Stages

private structure SetupInstruction (i : Instr) : Prop where
  pc : ∀ s, s.ms = none → (step i s).rip = s.rip + BitVec.ofNat 64 i.len
  live : ∀ s, s.ms = none → (step i s).ms = none
  memory : ∀ s, s.ms = none → (step i s).mem = s.mem
  effects : ∀ s, s.ms = none → SafeEffect s i []

private theorem setup_setReg (i : Instr) (d : GPR) (f : Cpu → Val)
    (noMemory : ∀ (s : Cpu) (m : Mem), f {s with mem := m} = f s)
    (semantics : ∀ s, s.ms = none → step i s =
      {s with regs := s.regs.set d (f s), rip := s.rip + BitVec.ofNat 64 i.len}) :
    SetupInstruction i := by
  constructor
  · intro s live; rw [semantics s live]
  · intro s live; rw [semantics s live]; exact live
  · intro s live; rw [semantics s live]
  · intro s live
    refine ⟨?_, fun m _ => ⟨.none, fun _ h => h.elim, ?_, ?_⟩⟩
    all_goals rw [semantics s live]
    · rfl
    · rfl
    · rw [semantics {s with mem := m} live, noMemory s m]; rfl

private theorem mov_setup (d r : GPR) : SetupInstruction (mov d r) :=
  setup_setReg _ d (fun s => s.regs.get r) (fun _ _ => rfl) fun s live => mov_effect s d r live

private theorem based_setup (d r : GPR) (v : Val) (n : Nat) :
    SetupInstruction (based d r v n) :=
  setup_setReg _ d (fun s => s.regs.get r + v) (fun _ _ => rfl) fun s live => lea_based s d r v n live

private theorem adr_setup (d : GPR) (v : Val) : SetupInstruction (adr d v) :=
  setup_setReg _ d (fun s => s.rip + 7#64 + v) (fun _ _ => rfl) fun s live => lea_relative s d v live

private inductive SetupCode : Nat → List Instr → Prop where
  | nil (offset : Nat) : SetupCode offset []
  | cons {off : Nat} {i : Instr} {rest : List Instr}
      (found : decodeAt seedDecode image off = some i)
      (fits : off < 2 ^ 64) (extent : off + i.len ≤ byteLength image)
      (allowed : SetupInstruction i) (tail : SetupCode (off + i.len) rest) :
      SetupCode off (i :: rest)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem setup_decoded (stage : Stage) : SetupCode (stageStart stage) (stageSetup stage) := by
  cases stage <;>
    repeat' first
      | exact SetupCode.nil _
      | apply SetupCode.cons
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · first | apply mov_setup | apply based_setup | apply adr_setup

private theorem SetupCode.running {off code} (checked : SetupCode off code) (s : Cpu)
    (live : s.ms = none) : (execute code s).ms = none := by
  induction checked generalizing s with
  | nil => exact live
  | cons _ _ _ allowed _ ih => exact ih _ (allowed.live s live)

theorem setup_live (stage : Stage) (s : Cpu) (live : s.ms = none) :
    (execute (stageSetup stage) s).ms = none :=
  (setup_decoded stage).running s live

private def ownsFetch {scope : BorrowScope} {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (extent : off + i.len ≤ byteLength image) (pc : s.rip = base + BitVec.ofNat 64 off) :
    ∀ j < i.len, scope.protected (s.rip + BitVec.ofNat 64 j) := by
  intro j small
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact owned _ (by omega)

def setupTrace : Val → List Instr → List Event
  | _, [] => []
  | pc, i :: rest => (pc, i, []) :: setupTrace (pc + BitVec.ofNat 64 i.len) rest

private theorem setup_replay {scope : BorrowScope} {base : Val} {s : Cpu} {off : Nat}
    {code : List Instr} (checked : SetupCode off code)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (text : loaded image base s)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j)) :
    Replay scope s (setupTrace s.rip code) (execute code s) ∧
      (execute code s).ms = none ∧ (execute code s).mem = s.mem := by
  induction checked generalizing s with
  | nil => exact ⟨.nil _, live, rfl⟩
  | @cons off i rest found fits extent allowed tail ih =>
    have fetched := fetch_loaded text pc fits found
    have nextPC : (step i s).rip = base + BitVec.ofNat 64 (off + i.len) := by
      rw [allowed.pc s live, pc, BitVec.ofNat_add, BitVec.add_assoc]
    have nextText : loaded image base (step i s) := by
      unfold loaded
      rw [allowed.memory s live]
      exact text
    obtain ⟨later, running, unchanged⟩ := ih nextPC (allowed.live s live) nextText
    have access : CallAccess scope (ReportedAccess s.rip i []) := by
      refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
      · rintro p (⟨j, bound, rfl⟩ | ⟨a, present, _⟩)
        · exact ownsFetch owned extent pc j bound
        · simp at present
      · rintro p ⟨a, present, _⟩
        simp at present
    refine ⟨?_, running, unchanged.trans (allowed.memory s live)⟩
    simp only [setupTrace, execute]
    rw [← allowed.pc s live]
    exact .step ⟨seedDecode, image, base, owned, fetched⟩ live (allowed.effects s live) access later

def callDelta (stage : Stage) : Val :=
  BitVec.ofNat 64 (stageTarget stage) - BitVec.ofNat 64 (stageSite stage + 5)

def childEntry (stage : Stage) (s : Cpu) :=
  step (seedCall (callDelta stage)) (execute (stageSetup stage) s)

def dispatchTrace (stage : Stage) (base sp : Val) : List Event :=
  setupTrace (base + BitVec.ofNat 64 (stageStart stage)) (stageSetup stage) ++
    [(base + BitVec.ofNat 64 (stageSite stage), seedCall (callDelta stage), [⟨true, sp - 8#64, 8⟩])]

private theorem call_effects (s : Cpu) (d : Val) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + d) = true) : SafeEffect s (seedCall d) (seedCallAccess s) := by
  change SafeEffect s ⟨.call (.rel d), 5⟩ [⟨true, s.regs.get .rsp - 8#64, 8⟩]
  refine ⟨?_, ?_⟩
  · rw [direct_call _ _ live target]
    rfl
  intro m _
  rw [direct_call _ _ live target, direct_call {s with mem := m} _ live target]
  exact ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64),
    fun _ hit => ⟨_, List.mem_singleton_self _, rfl, hit⟩, rfl, rfl⟩

set_option maxRecDepth 12000 in
theorem dispatch_replay {scope : BorrowScope} {base : Val} {s : Cpu} (stage : Stage)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart stage)) (live : s.ms = none)
    (text : loaded image base s)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (returnSlot : ∀ j < 8, scope.exclusive (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j))
    (target : canonical (base + BitVec.ofNat 64 (stageTarget stage)) = true) :
    Replay scope s (dispatchTrace stage base (s.regs.get .rsp)) (childEntry stage s) ∧
      (childEntry stage s).rip = base + BitVec.ofNat 64 (stageTarget stage) ∧
      (childEntry stage s).regs.get .rsp = s.regs.get .rsp - 8#64 ∧
      (childEntry stage s).mem.readSize .q ((childEntry stage s).regs.get .rsp) =
        base + BitVec.ofNat 64 (stageSite stage + 5) ∧ (childEntry stage s).ms = none := by
  obtain ⟨setup, running, unchanged⟩ := setup_replay (setup_decoded stage) pc live text owned
  let before := execute (stageSetup stage) s
  have args := stage_arguments stage s live
  have site : before.rip = base + BitVec.ofNat 64 (stageSite stage) := by
    rw [show before.rip = _ from args.2.2.2, pc, stageSite, BitVec.ofNat_add, BitVec.add_assoc]
  have destination : before.rip + 5#64 + callDelta stage = base + BitVec.ofNat 64 (stageTarget stage) := by
    rw [site, callDelta, BitVec.ofNat_add]
    bv_omega
  have canon : canonical (before.rip + 5#64 + callDelta stage) = true := destination.symm ▸ target
  have stillText : loaded image base before := by
    unfold loaded
    rw [show before.mem = _ from unchanged]
    exact text
  have fits : stageSite stage < 2 ^ 64 := by cases stage <;> decide +kernel
  have extent : stageSite stage + (seedCall (callDelta stage)).len ≤ byteLength image := by
    cases stage <;> decide +kernel
  have fetched := fetch_loaded stillText site fits (stage_decodes stage).2
  have stack : before.regs.get .rsp = s.regs.get .rsp := args.2.1
  have access : CallAccess scope (ReportedAccess before.rip (seedCall (callDelta stage)) (seedCallAccess before)) := by
    refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
    · rintro p (⟨j, small, rfl⟩ | ⟨a, seen, read, _⟩)
      · exact ownsFetch owned extent site j small
      · rw [seedCallAccess, List.mem_singleton] at seen
        subst a
        cases read
    · rintro p ⟨a, seen, _, j, small, rfl⟩
      rw [seedCallAccess, List.mem_singleton] at seen
      subst a
      change scope.exclusive (before.regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
      rw [stack]
      exact returnSlot j small
  have callPath : Replay scope before
      [(before.rip, seedCall (callDelta stage), seedCallAccess before)] (childEntry stage s) :=
    .step ⟨seedDecode, image, base, owned, fetched⟩ running (call_effects _ _ running canon) access (.nil _)
  have machine := direct_call before (callDelta stage) running canon
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dispatchTrace, ← pc, ← site, ← stack]
    exact setup.append callPath
  · change (step (seedCall (callDelta stage)) before).rip = _
    rw [show step (seedCall (callDelta stage)) before = _ from machine]
    exact destination
  · change (step (seedCall (callDelta stage)) before).regs.get .rsp = _
    rw [show step (seedCall (callDelta stage)) before = _ from machine]
    simp [Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get_set_same, stack]
  · change (step (seedCall (callDelta stage)) before).mem.readSize .q
      ((step (seedCall (callDelta stage)) before).regs.get .rsp) = _
    rw [show step (seedCall (callDelta stage)) before = _ from machine]
    simp [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Regs.get_set_same,
      read64_write64, site, BitVec.ofNat_add, BitVec.add_assoc]
  · change (step (seedCall (callDelta stage)) before).ms = none
    rw [show step (seedCall (callDelta stage)) before = _ from machine]
    exact running

#print axioms dispatch_replay

end Crypto.Ed25519.Sign.X86_64
