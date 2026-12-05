import Proofs.KzgFrInverse.RISCVPublicBody

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (observations)

attribute [local irreducible] bodyOutput copiedOutput readyScan outputCursors

private theorem output_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    outputEvents a.cpu = outputEvents b.cpu := by
  have l := a.body
  have r := b.body
  have pc := l.pc.trans r.pc.symm
  have stack := l.stack.trans ((congrArg (· - 288#64) same.stack).trans r.stack.symm)
  have dest := l.destination.trans (same.destination.trans r.destination.symm)
  have observational : observations outputSetup (bodyOutput a.cpu) = observations outputSetup (bodyOutput b.cpu) := by
    rw [out_cursors_trace, out_cursors_trace, pc]
  obtain ⟨pcA, srcA, dstA, countA, _, _⟩ := output_cursors_effect (bodyOutput a.cpu)
  obtain ⟨pcB, srcB, dstB, countB, _, _⟩ := output_cursors_effect (bodyOutput b.cpu)
  have cursorsCfg (s : CPU) : outputCursors s = run outputSetup (bodyOutput s) := by unfold outputCursors; rfl
  have publicCursors : PublicCopy (outputCursors a.cpu) (outputCursors b.cpu) := by
    rw [cursorsCfg a.cpu, cursorsCfg b.cpu]
    exact ⟨pcA.trans ((congrArg (· + 6#64) pc).trans pcB.symm), srcA.trans (stack.trans srcB.symm),
      dstA.trans (dest.trans dstB.symm), countA.trans countB.symm⟩
  exact congrArg₂ List.append observational (copy_events_public 4 publicCursors)

private theorem power_exit_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    powerFinishEvents a.cpu = powerFinishEvents b.cpu := by
  have one := a.output_pointer
  have two := b.output_pointer
  have ptr := one.2.trans (a.body.stack.trans ((congrArg (· - 288#64) same.stack).trans
    (two.2.trans b.body.stack).symm))
  unfold powerFinishEvents
  rw [(restored_frame_observations (copiedOutput a.cpu)).2, (restored_frame_observations (copiedOutput b.cpu)).2,
    one.1, two.1, ptr]

private theorem inverse_exit_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    inverseFinishEvents a.cpu = inverseFinishEvents b.cpu := by
  have one := a.power_return
  have two := b.power_return
  have sp := one.2.2.1.trans ((congrArg (· - 112#64) same.stack).trans two.2.2.1.symm)
  unfold inverseFinishEvents
  rw [(restored_frame_observations (powerReturned a.cpu)).1, (restored_frame_observations (powerReturned b.cpu)).1,
    one.2.1, two.2.1, sp]

theorem serial_events_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    serialEvents a.cpu = serialEvents b.cpu := by
  unfold serialEvents beforeInverseReturnEvents beforePowerReturnEvents
  rw [setup_prefix_public same, body_events_public same, output_public same, power_exit_public same, inverse_exit_public same]

end Crypto.Kzg.FrInverse.RISCV64
