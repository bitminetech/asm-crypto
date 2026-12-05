import Proofs.KzgRootsOfUnity.RISCVPairedLoop
import Proofs.KzgRootsOfUnity.RISCVFinish
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Kzg.FrInverse.RISCV64 (restored_frame_observations)

theorem finish_events_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations exit s = observations exit t := by
  unfold exit
  rw [observations_core, observations_core, (restored_frame_observations s).2,
    (restored_frame_observations t).2, pc, stack]

theorem paired_tail {base : Addr} {s t u v : CPU} {order : Nat}
    (a : Invocation base s order) (b : Invocation base t order)
    (left : LoopStart base s u order 1) (right : LoopStart base t v order 1)
    (stack : s.reg 2#5 = t.reg 2#5) (table : s.reg 10#5 = t.reg 10#5)
    (two : 2 ≤ order) (fits : order ≤ 2 ^ 32) :
    ∃ x y events, LinkedReplay base u events x ∧ LinkedReplay base v events y := by
  obtain ⟨x, y, events, pathA, pathB, endA, endB⟩ :=
    paired_loop a b left right stack table (by decide) (by omega) fits
  have tailA := finish_path a endA
  have tailB := finish_path b endB
  rw [← finish_events_public (endA.pc.trans endB.pc.symm)
    (endA.stack.trans ((congrArg (· - 176#64) stack).trans endB.stack.symm))] at tailB
  exact ⟨_, _, _, pathA.append tailA, pathB.append tailB⟩

end Crypto.Kzg.RootsOfUnity.RISCV64
