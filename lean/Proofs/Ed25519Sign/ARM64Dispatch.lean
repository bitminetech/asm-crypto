import Proofs.Ed25519Sign.ARM64Stages
import Proofs.ARM64.LinkedExecution

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (decodeAt localInstruction)
open Crypto.ARM64.Linked (Operation PureOperation LinkedExecution LinkedSchedule)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_effect)

abbrev rootImage (base : BitVec 64) (_ : Unit) := program base

private structure SetupOperation (op : Instr) : Prop where
  legal : Operation op
  observation : ∀ s, dataAccesses op s = []
  control : ∀ s, (execute op s).pc = s.pc + 4#64
  status : ∀ s, (execute op s).status = s.status
  memory : ∀ s, (execute op s).mem = s.mem
  stack : ∀ s, (execute op s).sp = s.sp

private theorem setup_add (d r : Reg) (n : BitVec 12) (h : d ≠ .sp) :
    SetupOperation (.addSubImm .W64 .ADD d r n false) := by
  constructor
  · exact .localStep rfl
  · intro s; rfl
  · intro s; cases d <;> rfl
  · intro s; cases d <;> rfl
  · intro s; cases d <;> rfl
  · intro s; cases d <;> first | rfl | contradiction

private theorem setup_mov (d r : Reg) (h : d ≠ .sp) :
    SetupOperation (.logicalShift .W64 .ORR d .xzr r .LSL 0) := by
  constructor
  · exact .localStep rfl
  · intro s; rfl
  · intro s; cases d <;> rfl
  · intro s; cases d <;> rfl
  · intro s; cases d <;> rfl
  · intro s; cases d <;> first | rfl | contradiction

private theorem setup_adr (d : Reg) (delta : BitVec 64) (h : d ≠ .sp) :
    SetupOperation (.adr false d delta) := by
  have pure : PureOperation (.adr false d delta) := by
    constructor <;> intro s <;> cases d <;> cases s <;> rfl
  exact ⟨.pure pure, pure.noAccess, by intro s; cases d <;> rfl,
    by intro s; cases d <;> rfl, pure.keepsMemory,
    by intro s; cases d <;> first | rfl | contradiction⟩

private theorem setup_nop : SetupOperation .nop := by
  have pure : PureOperation .nop := by
    constructor <;> intro s <;> cases s <;> rfl
  exact ⟨.pure pure, pure.noAccess, fun _ => rfl, fun _ => rfl, pure.keepsMemory, fun _ => rfl⟩

private inductive SetupCode : Nat → List Instr → Prop where
  | nil (offset : Nat) : SetupCode offset []
  | cons {offset : Nat} {head : Instr} {tail : List Instr}
      (decoded : decodeAt program offset = some head)
      (inText : offset + 4 ≤ 300)
      (allowed : SetupOperation head)
      (rest : SetupCode (offset + 4) tail) : SetupCode offset (head :: tail)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem setup_decoded (stage : Stage) : SetupCode (stageStart stage) (stageSetup stage) := by
  cases stage <;>
    repeat' first
      | exact SetupCode.nil _
      | apply SetupCode.cons
        · decide +kernel
        · decide +kernel
        · first
          | apply setup_add; decide +kernel
          | apply setup_mov; decide +kernel
          | apply setup_adr; decide +kernel
          | exact setup_nop

private def fetchOnlyOwned (scope : BorrowScope) (op : Instr) (s : State)
    (noData : dataAccesses op s = [])
    (owned : ∀ (j : Nat), j < 4 → scope.protected (s.pc + BitVec.ofNat 64 j)) :
    CallAccess scope (observedAccessEvent (instructionObservation op s)) := by
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro p (⟨j, below, rfl⟩ | ⟨access, present, _⟩)
    · exact owned j below
    · simp [instructionObservation, noData] at present
  · rintro p ⟨access, present, _⟩
    simp [instructionObservation, noData] at present

private theorem loadedInstruction {base : BitVec 64} {s : State} {offset : Nat} {op : Instr}
    (fits : offset < 2 ^ 64) (decoding : decodeAt program offset = some op)
    (pc : s.pc = base + BitVec.ofNat 64 offset) :
    (program base).fetch s.pc = some op := by
  have here : (s.pc - base).toNat = offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change ((program base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rw [here]
  exact decoding

private def ownsWord {scope : BorrowScope} {base : BitVec 64} {s : State} {offset : Nat}
    (owned : ∀ i < 300, scope.protected (base + BitVec.ofNat 64 i))
    (within : offset + 4 ≤ 300) (pc : s.pc = base + BitVec.ofNat 64 offset) :
    ∀ j < 4, scope.protected (s.pc + BitVec.ofNat 64 j) := by
  intro j small
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact owned (offset + j) (by omega)

def setupTrace : Nat → BitVec 64 → BitVec 64 → List InstructionObservation
  | 0, _, _ => []
  | n + 1, pc, sp => ⟨pc, pc + 4#64, sp, sp, []⟩ :: setupTrace n (pc + 4#64) sp

private theorem setup_replay {base : BitVec 64} {s : State} {offset : Nat} {scope : BorrowScope}
    {code : List Instr} (checked : SetupCode offset code)
    (pc : s.pc = base + BitVec.ofNat 64 offset)
    (live : s.status = .Running) (text : (program base).CodeLoaded s.mem)
    (owned : ∀ i < 300, scope.protected (base + BitVec.ofNat 64 i)) :
    ∃ events, LinkedExecution (rootImage base) s events (runDecoded code s) ∧
      events.length = code.length ∧
      (∀ e ∈ events, CallAccess scope (observedAccessEvent e)) ∧
      events = setupTrace code.length s.pc s.sp := by
  induction checked generalizing s with
  | nil off => exact ⟨[], .nil _ live, rfl, by simp, rfl⟩
  | @cons off head tail decoded inText allowed rest ih =>
    have fetched := loadedInstruction (by omega : off < 2 ^ 64) decoded pc
    have nextPC : (execute head s).pc = base + BitVec.ofNat 64 (off + 4) := by
      rw [allowed.control, pc, BitVec.ofNat_add, BitVec.add_assoc]
    have nextLive := (allowed.status s).trans live
    have nextText : (program base).CodeLoaded (execute head s).mem := by
      rw [allowed.memory]
      exact text
    obtain ⟨events, later, length, accesses, shape⟩ := ih nextPC nextLive nextText
    refine ⟨_, .step (routine := ()) allowed.legal live fetched (loaded_fetch_of_fetch text fetched) later,
      by simp [length], fun e seen => (List.mem_cons.mp seen).elim
        (fun eq => eq ▸ fetchOnlyOwned scope head s (allowed.observation s) (ownsWord owned inText pc))
        (accesses e), ?_⟩
    rw [shape]
    unfold instructionObservation
    change InstructionObservation.mk s.pc (execute head s).pc s.sp (execute head s).sp
      (dataAccesses head s) :: _ = _
    rw [allowed.control, allowed.stack, allowed.observation]
    simp only [List.length_cons, setupTrace]

def callDelta (stage : Stage) : BitVec 64 :=
  BitVec.ofNat 64 (stageTarget stage) - BitVec.ofNat 64 (stageSite stage)

def childEntry (stage : Stage) (s : State) :=
  linkedBranch (runDecoded (stageSetup stage) s) (callDelta stage)

def dispatchTrace (stage : Stage) (base sp : BitVec 64) : List InstructionObservation :=
  setupTrace (stageSetup stage).length (base + BitVec.ofNat 64 (stageStart stage)) sp ++
    [⟨base + BitVec.ofNat 64 (stageSite stage), base + BitVec.ofNat 64 (stageTarget stage),
       sp, sp, []⟩]

theorem dispatch_replay {base : BitVec 64} {s : State} {scope : BorrowScope} (stage : Stage)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart stage))
    (live : s.status = .Running) (text : (program base).CodeLoaded s.mem)
    (owned : ∀ i < 300, scope.protected (base + BitVec.ofNat 64 i)) :
    ∃ events, LinkedExecution (rootImage base) s events (childEntry stage s) ∧
      events.length = (stageSetup stage).length + 1 ∧
      (∀ e ∈ events, CallAccess scope (observedAccessEvent e)) ∧
      (childEntry stage s).mem = s.mem ∧ events = dispatchTrace stage base s.sp := by
  obtain ⟨events, setup, len, accesses, shape⟩ := setup_replay (setup_decoded stage) pc live text owned
  let before := runDecoded (stageSetup stage) s
  have branch := linkedBranch_effect before (callDelta stage)
  have setupArgs := stage_arguments stage s
  have callPC : before.pc = base + BitVec.ofNat 64 (stageSite stage) := by
    rw [show before.pc = _ from setupArgs.2.2.2, pc, stageSite, BitVec.ofNat_add, BitVec.add_assoc]
  have callLive : before.status = .Running := by
    cases stage <;> exact live
  have callerText := setup.keeps_code text
  have bound : stageSite stage + 4 ≤ 300 := by cases stage <;> decide +kernel
  have fetched := loadedInstruction (by omega : stageSite stage < 2 ^ 64)
    (stage_decodes stage).2 callPC
  have tail : LinkedExecution (rootImage base) before
      [instructionObservation (.bl (callDelta stage)) before] (childEntry stage s) :=
    .step (routine := ()) (.call _) callLive fetched (loaded_fetch_of_fetch callerText fetched)
      (.nil _ (branch.status.trans callLive))
  refine ⟨_, setup.append tail, by simp [len], ?_, branch.memory.trans setupArgs.2.2.1, ?_⟩
  · intro e seen
    rcases List.mem_append.mp seen with h | h
    · exact accesses e h
    · rw [List.mem_singleton.mp h]
      exact fetchOnlyOwned scope (.bl (callDelta stage)) before rfl (ownsWord owned bound callPC)
  · rw [dispatchTrace, shape, pc]
    have stack : before.sp = s.sp := setupArgs.2.1
    have target : (childEntry stage s).pc = base + BitVec.ofNat 64 (stageTarget stage) := by
      rw [show (childEntry stage s).pc = _ from branch.target, callPC, callDelta,
        BitVec.add_assoc]
      bv_omega
    change _ ++ [InstructionObservation.mk before.pc (childEntry stage s).pc before.sp before.sp []] = _
    rw [callPC, target, stack]

theorem dispatch_scheduled {base : BitVec 64} {s : State} {scope : BorrowScope} (stage : Stage)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart stage))
    (live : s.status = .Running) (text : (program base).CodeLoaded s.mem)
    (owned : ∀ i < 300, scope.protected (base + BitVec.ofNat 64 i))
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out events, LinkedSchedule (rootImage base) env tick s events out ∧
      events.length = (stageSetup stage).length + 1 ∧
      CPUProjection out = CPUProjection (childEntry stage s) ∧
      SameCellsOn scope.protected s.mem out.mem ∧
      (∀ e ∈ events, CallAccess scope (observedAccessEvent e)) ∧
      events = dispatchTrace stage base s.sp := by
  obtain ⟨events, replay, count, access, same, shape⟩ := dispatch_replay stage pc live text owned
  obtain ⟨out, run, registers, cells⟩ :=
    replay.scheduled_owned env access tick s rfl (fun _ _ => rfl)
  exact ⟨out, events, run, count, registers.symm, same ▸ cells, access, shape⟩

#print axioms dispatch_replay
#print axioms dispatch_scheduled

end Crypto.Ed25519.Sign.ARM64
