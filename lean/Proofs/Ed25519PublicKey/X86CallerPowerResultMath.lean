import Proofs.Ed25519PublicKey.X86CallerPowerLoop
import Proofs.Ed25519PublicKey.X86CallerPowerValues
import Proofs.Ed25519PublicKey.X86PowerReference

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Invert (exponent)

structure PowerRoundMath (base : Val) (s : Cpu) (i : Fin 255) : Prop where
  square : SquareBindings s
  product : exponent.testBit i.val = true → ProductBindings s (fieldAt s (s.regs.get .rsp))
  probe : ExponentProbeBindings base s i
  skipped : powerAccumulator (powerProbed s) = powerAccumulator (powerSquared s)
  latch : (powerBeforeLatch base s).ms = none ∧ canonical ((powerBeforeLatch base s).rip - 60#64) = true
  kept : fieldAt (powerRound base s) ((powerRound base s).regs.get .rsp) = fieldAt s (s.regs.get .rsp)

private theorem powerLatch_memory (s : Cpu) (live : s.ms = none) (legal : canonical (s.rip - 60#64) = true) :
    (run powerLatchCode s).mem = s.mem := by
  let next := step Crypto.X25519.Invert.X86_64.decrement s
  have dec := Crypto.X25519.Invert.X86_64.decrement_effect s live
  have active : next.ms = none := (congrArg Cpu.ms dec).trans live
  have address : next.rip + 2#64 + (-66#64) = s.rip - 60#64 := by
    rw [show next.rip = _ from congrArg Cpu.rip dec, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  change (step ⟨.jcc .ge (-66#64), 2⟩ next).mem = _
  rw [step_jcc _ _ active (fun _ => address.symm ▸ legal)]
  change (step Crypto.X25519.Invert.X86_64.decrement s).mem = s.mem
  rw [dec]

private theorem fieldAt_sameMem (s t : Cpu) (p : Val) (eq : s.mem = t.mem) :
    fieldAt s p = fieldAt t p := by
  unfold fieldAt Crypto.X25519.Add.X86_64.memoryWords
  rw [eq]

set_option maxRecDepth 8192 in
private theorem powerSquareBinding {s} (values : PowerMultiplyValue false s)
    (sp : (powerSquared s).regs.get .rsp = s.regs.get .rsp) : SquareBindings s := by
  refine ⟨values.left, values.right, ?_⟩
  exact values.destination.trans (congrArg (· + 32#64) sp.symm)

set_option maxRecDepth 8192 in
private theorem powerProductBinding {s} (values : PowerMultiplyValue true (powerProbed s))
    (skipped : powerAccumulator (powerProbed s) = powerAccumulator (powerSquared s))
    (input : fieldAt (powerProbed s) ((powerProbed s).regs.get .rsp) = fieldAt s (s.regs.get .rsp)) :
    ProductBindings s (fieldAt s (s.regs.get .rsp)) := by
  have right := values.right
  change fieldAt (powerProductEntry s) ((powerProductEntry s).regs.get .rdx) =
    fieldAt (powerProbed s) ((powerProbed s).regs.get .rsp + 0#64) at right
  rw [BitVec.add_zero] at right
  refine ⟨values.left.trans skipped, right.trans input, ?_⟩
  have stack : (powerProducted s).regs.get .rsp = (powerProbed s).regs.get .rsp := values.resultStack
  exact values.destination.trans (congrArg (· + 32#64) stack.symm)

private theorem powerProbeValues {s t : Cpu} (mem : t.mem = s.mem) (stack : t.regs.get .rsp = s.regs.get .rsp) :
    powerAccumulator t = powerAccumulator s ∧ fieldAt t (t.regs.get .rsp) = fieldAt s (s.regs.get .rsp) := by
  unfold powerAccumulator
  rw [stack]
  exact ⟨fieldAt_sameMem _ _ _ mem, fieldAt_sameMem _ _ _ mem⟩

set_option maxRecDepth 8192 in
private theorem powerRoundInputInvariant {base s} (stack : (powerProbed s).regs.get .rsp = s.regs.get .rsp)
    (original : fieldAt (powerProbed s) ((powerProbed s).regs.get .rsp) = fieldAt s (s.regs.get .rsp))
    (taken : takesProduct base s → PowerMultiplyValue true (powerProbed s)) :
    fieldAt (powerBeforeLatch base s) (s.regs.get .rsp) = fieldAt s (s.regs.get .rsp) := by
  by_cases product : takesProduct base s
  · have chosen := taken product
    have kept : fieldAt (powerProducted s) ((powerProbed s).regs.get .rsp) =
        fieldAt (powerProbed s) ((powerProbed s).regs.get .rsp) := chosen.original
    rw [powerBeforeLatch, if_pos product]
    exact (congrArg (fieldAt (powerProducted s)) stack.symm).trans (kept.trans original)
  · rw [powerBeforeLatch, if_neg product]
    exact (congrArg (fieldAt (powerProbed s)) stack.symm).trans original

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem callerPowerRound_math {windows root auth s} (i : Fin 255)
    (memory : PowerMultiplyMemory (imageBase windows root .fieldPower) auth s)
    (table : PowerCallerExponent auth s)
    (pc : s.rip = imageBase windows root .fieldPower + 96#64) (live : s.ms = none)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    PowerRoundMath (imageBase windows root .fieldPower) s i := by
  let base := imageBase windows root .fieldPower
  have squared := callerPowerSquareStage i memory pc live count
  have stage := callerPowerPrefix i memory table pc live count
  have selected := callerPowerSelected stage memory
  have squareValues : PowerMultiplyValue false s :=
    powerMultiply_values (product := false) (s := s) squared.square live
  have square := powerSquareBinding squareValues squared.stack
  have probeMemory : (powerProbed s).mem = (powerSquared s).mem := callerPowerProbe_memory s i squared.live squared.counter
  have probeStack : (powerProbed s).regs.get .rsp = (powerSquared s).regs.get .rsp := stage.stack.trans squared.stack.symm
  have values := powerProbeValues probeMemory probeStack
  have original : fieldAt (powerProbed s) ((powerProbed s).regs.get .rsp) = fieldAt s (s.regs.get .rsp) :=
    values.2.trans ((congrArg (fieldAt (powerSquared s)) squared.stack).trans squareValues.original)
  have target : canonical (base + 156#64) = true := (memory.code.code 156 (by decide +kernel)).1
  have probedTable := table.follow squared.path squared.table
  have probe : ExponentProbeBindings base s i := ⟨squared.rip, squared.live, squared.counter, knownPowerWord i probedTable, target⟩
  have selectedValues (take : takesProduct base s) : PowerMultiplyValue true (powerProbed s) :=
    powerMultiply_values (product := true) (s := powerProbed s) (selected.product take) stage.probe.live
  have product (yes : exponent.testBit i.val = true) : ProductBindings s (fieldAt s (s.regs.get .rsp)) := by
    have take := (powerRound_takesProduct base s i probe.pc probe.live probe.index probe.table probe.target).mpr yes
    exact powerProductBinding (selectedValues take) values.1 original
  have legal : canonical ((powerBeforeLatch base s).rip - 60#64) = true := by
    rw [selected.pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact (memory.code.code 96 (by decide +kernel)).1
  have invariant := powerRoundInputInvariant stage.stack original selectedValues
  have done := callerPowerRound_fromMemory i memory table pc live count
  have kept : fieldAt (powerRound base s) ((powerRound base s).regs.get .rsp) = fieldAt s (s.regs.get .rsp) := by
    rw [done.stack]
    exact (fieldAt_sameMem _ _ _ (powerLatch_memory _ selected.live legal)).trans invariant
  exact ⟨square, product, probe, values.1, ⟨selected.live, legal⟩, kept⟩

end Crypto.Ed25519.PublicKey.X86_64
