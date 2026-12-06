import Proofs.Ed25519FePow.X86Loop
import Proofs.Ed25519PublicKey.X86CallerPowerResultMath

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.X86_64 (SquareBindings ProductBindings PowerMultiplyValue callerPowerMultiply_keeps
  callerPowerProbe_memory powerMultiply_values powerSquareBinding powerProductBinding powerProbeValues
  powerLatch_memory powerRoundInputInvariant fieldAt_sameMem fieldAt powerAccumulator powerSquared
  powerProbed powerBeforeLatch powerRound takesProduct powerMultiplyResult)

structure RoundMath (base : Val) (s : Cpu) (i : Fin 255) (e : Nat) : Prop where
  square : SquareBindings s
  probe : ProbeInputs base s i e
  product : e.testBit i.val = true → ProductBindings s (fieldAt s (s.regs.get .rsp))
  skipped : powerAccumulator (powerProbed s) = powerAccumulator (powerSquared s)
  latch : (powerBeforeLatch base s).ms = none ∧ canonical ((powerBeforeLatch base s).rip - 60#64) = true
  kept : fieldAt (powerRound base s) ((powerRound base s).regs.get .rsp) = fieldAt s (s.regs.get .rsp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem round_math {base auth s i e} (m : LoopMemory base auth s) (live : s.ms = none)
    (ran : RoundRun base auth s i e) : RoundMath base s i e := by
  have square := ran.probe.square
  have v : PowerMultiplyValue false s := powerMultiply_values square live
  have atIndex := ran.probe.squareIndex
  have stable : (powerProbed s).mem = (powerSquared s).mem :=
    callerPowerProbe_memory s i square.result.live atIndex
  have squareStack : (powerSquared s).regs.get .rsp = s.regs.get .rsp := v.resultStack
  have probeStack := ran.probe.stack.trans squareStack.symm
  have values := powerProbeValues stable probeStack
  have original : fieldAt (powerProbed s) ((powerProbed s).regs.get .rsp) = fieldAt s (s.regs.get .rsp) :=
    values.2.trans ((congrArg (fieldAt (powerSquared s)) squareStack).trans v.original)
  have target : canonical (base + 156#64) = true := (m.code.code 156 (by decide +kernel)).1
  have probe : ProbeInputs base s i e :=
    ⟨multiply_return (product := false) (base := base) (auth := auth) (s := s) square,
      square.result.live, atIndex, ran.probe.tableWord, target⟩
  have done (take : takesProduct base s) : PowerMultiplyValue true (powerProbed s) :=
    powerMultiply_values (ran.selected.product take) ran.probe.probe.live
  have product (yes : e.testBit i.val = true) : ProductBindings s (fieldAt s (s.regs.get .rsp)) := by
    have chosen : takesProduct base s := by simpa only [yes, if_true] using ran.probe.probe.pc
    exact powerProductBinding (done chosen) values.1 original
  have legal : canonical ((powerBeforeLatch base s).rip - 60#64) = true := by
    rw [ran.selected.pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact (m.code.code 96 (by decide +kernel)).1
  have invariant := powerRoundInputInvariant ran.probe.stack original done
  have keep : fieldAt (powerRound base s) ((powerRound base s).regs.get .rsp) = fieldAt s (s.regs.get .rsp) := by
    rw [ran.stack]
    exact (fieldAt_sameMem _ _ _ (powerLatch_memory _ ran.selected.live legal)).trans invariant
  exact ⟨powerSquareBinding v squareStack, probe, product, values.1, ⟨ran.selected.live, legal⟩, keep⟩

end Crypto.Ed25519.FePow.X86_64
