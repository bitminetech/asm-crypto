import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLaunch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Region Address Authority)
open Crypto.BlsFp12Mul.ARM64 (view)
open Crypto.KzgValidateG1.ARM64 (ComputeChallengeImage scopeAt)

variable {s v u : State} {b : Buffers} {q : Request} {fixed : Region → Prop}
  {base : Address} {c : CallSite} {k : Nat}

structure AccessRights (b : Buffers) (stk : Region) (fixed : Region → Prop) (s : State) : Prop where
  read : ∀ p, (ownership b stk fixed).protected p → s.mem.canRead p 1 = true
  write : ∀ p, (ownership b stk fixed).exclusive p → s.mem.canWrite p 1 = true

structure ValidatorImage (fixed : Region → Prop) (base : Address) (s : State) : Prop where
  image : ComputeChallengeImage base (view (scopeAt base s) s)
  covered : ∀ p, (scopeAt base s).shared p → ¬(Crypto.BlsG1Uncompress.ARM64.input s).Contains p →
    ∃ r, fixed r ∧ r.Contains p

theorem Launch.point (h : Launch s v u c base) (a : EntryData s b q fixed)
    (work : Working v b q k) (item : PointItem q)
    (input : v.readReg64 .x0 = (item.input b).base)
    (dest : v.readReg64 .x1 = b.point.base)
    (image : ValidatorImage fixed (c.target base) u)
    (rights : AccessRights b (stack s) fixed u)
    (live : v.status = .Running)
    (ret : (c.link base).toNat % 4 = 0) :
    PointEntry b q item (stack s) fixed (c.target base) u := by
  have raw := ((h.stable a work.ready).transport work.ready work.payload).1
  refine ⟨work.ready,raw,h.pc,image.image,h.first.trans input,h.second.trans dest,
    h.frame.room,h.frame.align,?_,h.frame.inside 2736 (by decide),image.covered,
    h.status.trans live,rights.read,rights.write⟩
  rw [h.link]
  exact ret

#print axioms Launch.point
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
