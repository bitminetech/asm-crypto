import Proofs.Ed25519Verify.ARM64DecodeCall
import Proofs.Ed25519Sign.ARM64Schedule

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (decodeAt localInstruction)
open Crypto.ARM64.Linked (Operation PureOperation LinkedExecution LinkedSchedule)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_effect)
open Crypto.Ed25519.Sign.ARM64 (setupTrace)

private def mov (d r : Reg) : Instr := .logicalShift .W64 .ORR d .xzr r .LSL 0
private def addi (d r : Reg) (n : BitVec 12) : Instr := .addSubImm .W64 .ADD d r n false

inductive Stage | decode | hash | reduce | baseMul | keyMul | negateX | negateT | add | encode

def stageStart : Stage → Nat
  | .decode => 32
  | .hash => 144
  | .reduce => 164
  | .baseMul => 176
  | .keyMul => 192
  | .negateX => 220
  | .negateT => 252
  | .add => 284
  | .encode => 300

def stageTarget : Stage → Nat
  | .decode => 0xde0
  | .hash => 0x240
  | .reduce => 0x2e0
  | .baseMul | .keyMul => 0x7b0
  | .negateX | .negateT => 0x14f0
  | .add => 0x970
  | .encode => 0xd30

def stageSetup : Stage → List Instr
  | .decode => decoderSetup
  | .hash => [addi .x0 .sp 448, .adr false .x1 0x234#64, mov .x2 .x20, addi .x3 .sp 384]
  | .reduce => [addi .x1 .sp 448, addi .x0 .sp 384]
  | .baseMul => [addi .x0 .x21 32, .adr false .x1 0x15bc#64, addi .x2 .sp 128]
  | .keyMul => [addi .x0 .sp 448, addi .x1 .sp 0, addi .x2 .sp 256]
  | .negateX => [addi .x0 .sp 576, addi .x1 .sp 256, addi .x2 .sp 0]
  | .negateT => [addi .x0 .sp 576, addi .x1 .sp 352, addi .x2 .sp 0]
  | .add => [addi .x0 .sp 128, addi .x1 .sp 256, addi .x2 .sp 384]
  | .encode => [addi .x1 .sp 0, addi .x0 .sp 384]

def stageSite (stage : Stage) := stageStart stage + 4 * (stageSetup stage).length

def callDelta (stage : Stage) : BitVec 64 :=
  BitVec.ofNat 64 (stageTarget stage) - BitVec.ofNat 64 (stageSite stage)

set_option maxRecDepth 12000 in
theorem call_decoded (stage : Stage) : decodeAt program (stageSite stage) = some (.bl (callDelta stage)) := by
  cases stage <;> decide +kernel

def entryExtent := 416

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
      (inText : offset + 4 ≤ entryExtent)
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

private theorem SetupCode.effects {offset code} (setup : SetupCode offset code) (s : State) :
    let out := runDecoded code s
    out.status = s.status ∧ out.sp = s.sp ∧ out.mem = s.mem ∧
      out.pc = s.pc + BitVec.ofNat 64 (4 * code.length) := by
  induction setup generalizing s with
  | nil off => simp [runDecoded]
  | @cons off head tail decode inText step remains ih =>
    obtain ⟨live, stack, memory, pc⟩ := ih (execute head s)
    change (runDecoded tail (execute head s)).status = s.status ∧
      (runDecoded tail (execute head s)).sp = s.sp ∧ (runDecoded tail (execute head s)).mem = s.mem ∧
      (runDecoded tail (execute head s)).pc = s.pc + BitVec.ofNat 64 (4 * (tail.length+1))
    refine ⟨live.trans (step.status s), stack.trans (step.stack s), memory.trans (step.memory s), ?_⟩
    rw [pc, step.control, Nat.mul_succ, BitVec.ofNat_add]
    bv_omega

theorem stage_arguments (stage : Stage) (s : State) :
    let out := runDecoded (stageSetup stage) s
    out.status = s.status ∧ out.sp = s.sp ∧ out.mem = s.mem ∧
      out.pc = s.pc + BitVec.ofNat 64 (4 * (stageSetup stage).length) :=
  (setup_decoded stage).effects s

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
    (owned : ∀ i < entryExtent, scope.protected (base + BitVec.ofNat 64 i))
    (within : offset + 4 ≤ entryExtent) (pc : s.pc = base + BitVec.ofNat 64 offset) :
    ∀ j < 4, scope.protected (s.pc + BitVec.ofNat 64 j) := by
  intro j small
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact owned (offset + j) (by omega)

private theorem setup_replay {base : BitVec 64} {s : State} {offset : Nat} {scope : BorrowScope}
    {code : List Instr} (checked : SetupCode offset code)
    (pc : s.pc = base + BitVec.ofNat 64 offset)
    (live : s.status = .Running) (text : (program base).CodeLoaded s.mem)
    (owned : ∀ i < entryExtent, scope.protected (base + BitVec.ofNat 64 i)) :
    ∃ events, LinkedExecution (rootImage base) s events (runDecoded code s) ∧
      events.length = code.length ∧
      (∀ e ∈ events, CallAccess scope (observedAccessEvent e)) ∧
      events = setupTrace code.length s.pc s.sp := by
  induction checked generalizing s with
  | nil off => exact ⟨[], .nil _ live, rfl, by simp, rfl⟩
  | @cons off head tail decoded inText allowed rest ih =>
    have fetched := loadedInstruction (by unfold entryExtent at inText; omega : off < 2 ^ 64) decoded pc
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

def childEntry (stage : Stage) (s : State) :=
  linkedBranch (runDecoded (stageSetup stage) s) (callDelta stage)

def dispatchTrace (stage : Stage) (base sp : BitVec 64) : List InstructionObservation :=
  setupTrace (stageSetup stage).length (base + BitVec.ofNat 64 (stageStart stage)) sp ++
    [⟨base + BitVec.ofNat 64 (stageSite stage), base + BitVec.ofNat 64 (stageTarget stage),
       sp, sp, []⟩]

theorem dispatch_replay {base : BitVec 64} {s : State} {scope : BorrowScope} (stage : Stage)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart stage))
    (live : s.status = .Running) (text : (program base).CodeLoaded s.mem)
    (owned : ∀ i < entryExtent, scope.protected (base + BitVec.ofNat 64 i)) :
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
  have callLive : before.status = .Running := setupArgs.1.trans live
  have callerText := setup.keeps_code text
  have bound : stageSite stage + 4 ≤ entryExtent := by cases stage <;> decide +kernel
  have fetched := loadedInstruction (by unfold entryExtent at bound; omega : stageSite stage < 2 ^ 64)
    (call_decoded stage) callPC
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
    (owned : ∀ i < entryExtent, scope.protected (base + BitVec.ofNat 64 i))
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

end Crypto.Ed25519.Verify.ARM64
