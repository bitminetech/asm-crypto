import Proofs.Ed25519PublicKey.ARM64PowerStack
import Proofs.Ed25519PublicKey.ARM64PointSelectTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded addWithCarry64_sub)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.Reference.SHA512Block (Word)

private theorem counterCondition :
    ∀ i : Fin 255,
      Arm64.ConditionHolds .GE (Arm64.AddWithCarry64 (BitVec.ofNat 64 i.val) (~~~1#64) true).2 =
        decide (0 < i.val) := by decide +kernel

def powerLatchEvents (pc sp : Word) (i : Fin 255) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, if 0 < i.val then pc - 48#64 else pc + 8#64, sp, sp, []⟩]

set_option maxRecDepth 8192 in
theorem powerLatch_observes (s : Arm64.State) (i : Fin 255) (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val) :
    observeDecoded powerLatch s = powerLatchEvents s.pc s.sp i := by
  let arithmetic : Arm64.Instr := .addSubImm .W64 .SUBS .x20 .x20 1#12 false
  let branch : Arm64.Instr := .bCond .GE (-52#64)
  let next := execute arithmetic s
  have readyPC : next.pc = s.pc + 4#64 := rfl
  have readySP : next.sp = s.sp := rfl
  have flags : next.pstate = (Arm64.AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).2 := rfl
  have taken : Arm64.ConditionHolds .GE next.pstate = decide (0 < i.val) := by rw [flags, counter, counterCondition]
  have resultPC : (runDecoded powerLatch s).pc = if 0 < i.val then s.pc - 48#64 else s.pc + 8#64 := by
    change (if Arm64.ConditionHolds .GE next.pstate then next.setPC (next.pc + (-52#64)) else next.advancePC).pc = _
    rw [taken]
    by_cases more : 0 < i.val <;> simp only [more, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
    · change next.pc + (-52#64) = s.pc - 48#64
      rw [readyPC, BitVec.sub_eq_add_neg, BitVec.add_assoc, show 4#64 + (-52#64) = -48#64 from rfl]
    · change next.pc + 4#64 = s.pc + 8#64
      rw [readyPC, BitVec.add_assoc, show 4#64 + 4#64 = 8#64 from rfl]
  have resultSP := (latch_frame s).2
  change [instructionObservation arithmetic s, instructionObservation branch next] = _
  change [InstructionObservation.mk s.pc next.pc s.sp next.sp [],
    InstructionObservation.mk next.pc (runDecoded powerLatch s).pc next.sp (runDecoded powerLatch s).sp []] = _
  rw [readyPC, readySP, resultPC, resultSP]
  rfl

theorem powerLatch_public {s t : Arm64.State} (i : Fin 255)
    (left : s.readReg64 .x20 = BitVec.ofNat 64 i.val) (right : t.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    observeDecoded powerLatch s = observeDecoded powerLatch t := by
  rw [powerLatch_observes s i left, powerLatch_observes t i right, pc, sp]

theorem powerLatch_replaysPublic {base : Word} {s : Arm64.State} (i : Fin 255)
    (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (pc : s.pc = base + 120#64) (code : (powerProgram base).CodeLoaded s.mem)
    (running : (runDecoded powerLatch s).status = .Running) :
    Replay (powerProgram base) s powerLatch (powerLatchEvents s.pc s.sp i) (runDecoded powerLatch s) := by
  have checked : checkStraightLine powerProgram 120 powerLatch = true := by decide +kernel
  obtain ⟨events, path⟩ := fragment_replay checked pc code running
  rw [observations_exact path, powerLatch_observes s i counter] at path
  exact path

private theorem probeKeepsCounter (s : Arm64.State) : (powerChosen s).readReg64 .x20 = s.readReg64 .x20 := by
  have load : (powerLoaded s).readReg64 .x20 = s.readReg64 .x20 :=
    (decoded_register_frame (· == 20) powerProbeLoad s (by decide +kernel)).regs 20 (by decide)
  have shift : (powerShifted s).readReg64 .x20 = (powerLoaded s).readReg64 .x20 := by
    rw [powerShifted, Crypto.X25519.Invert.ARM64.shift_effect]
    rfl
  have branch : (powerChosen s).readReg64 .x20 = (powerShifted s).readReg64 .x20 := by
    rw [powerChosen, Crypto.X25519.Invert.ARM64.skip_effect]
    split <;> rfl
  exact branch.trans (shift.trans load)

private theorem productKeepsCounter (s : Arm64.State) :
    (productEntry s).readReg64 .x20 = (powerChosen (squared s)).readReg64 .x20 := by
  have link (t : Arm64.State) (disp : Word) : (linkedBranch t disp).readReg64 .x20 = t.readReg64 .x20 := rfl
  exact (link (productSite s) _).trans
    ((decoded_register_frame (· == 20) powerProductArgs (powerChosen (squared s)) (by decide +kernel)).regs 20 (by decide))

attribute [local irreducible] powerChosen squared productEntry multiplied

set_option maxRecDepth 8192 in
theorem powerSelected_counter {base s index} (placement : PowerRoundPlacement base s index) :
    (powerRoundSelected base s).readReg64 .x20 = BitVec.ofNat 64 index.val := by
  have condition := (probeKeepsCounter (squared s)).trans placement.probe.index
  unfold powerRoundSelected
  split
  · next hit =>
    unfold multiplied
    exact ((field_result .mul _ (placement.product hit).field).keeps.regs 20 (by decide : nativeSaved 20 = true)).trans
      ((productKeepsCounter s).trans condition)
  · exact condition

set_option maxRecDepth 8192 in
theorem powerRound_latchPublic {base s index} (placement : PowerRoundPlacement base s index) :
    Replay (powerProgram base) (powerRoundSelected base s) powerLatch (powerLatchEvents (base + 120#64) s.sp index)
      (powerRound base s) := by
  have selected : (powerRoundSelected base s).sp = s.sp := by
    have after : (powerRound base s).sp = (powerRoundSelected base s).sp :=
      (latch_frame (powerRoundSelected base s)).2
    exact after.symm.trans (powerRound_stack placement)
  have native := powerLatch_replaysPublic index (powerSelected_counter placement) placement.latch
    placement.latchText placement.awake
  rw [placement.latch, selected] at native
  exact native

end Crypto.Ed25519.PublicKey.ARM64
