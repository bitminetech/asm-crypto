import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLaunch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Region Address Authority)
open Crypto.KzgValidateG1.RISCV64 (ComputeChallengeImage scopeAt)

variable {s v u : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop}
  {base : Address} {c : CallSite} {k : Nat}

structure AccessRights (b : Buffers) (stk : Region) (fixed : Region → Prop) (s : CPU) : Prop where
  read : ∀ p, (ownership b stk fixed).protected p → s.mem.canRead p 1 = true
  write : ∀ p, (ownership b stk fixed).exclusive p → s.mem.canWrite p 1 = true

structure ValidatorImage (fixed : Region → Prop) (base : Address) (s : CPU) : Prop where
  image : ComputeChallengeImage base s
  covered : ∀ p, (scopeAt base s).shared p → ¬(Crypto.BlsKeyValidatePoint.RISCV64.callerInput s).Contains p →
    ∃ r, fixed r ∧ r.Contains p

theorem Launch.point (h : Launch s v u c base) (a : EntryData s b q fixed)
    (work : Working v b q k) (item : PointItem q)
    (input : v.reg 10#5 = (item.input b).base)
    (dest : v.reg 11#5 = b.point.base)
    (image : ValidatorImage fixed (c.target base) u)
    (rights : AccessRights b (stack s) fixed u)
    (ret : (c.link base).toNat % 2 = 0) :
    PointEntry b q item (stack s) fixed (c.target base) u := by
  have raw := ((h.stable a work.ready).transport work.ready work.payload).1
  refine ⟨work.ready,raw,h.pc,image.image,h.first.trans input,h.second.trans dest,
    h.frame.room,h.frame.align,?_,h.frame.inside 2880 (by decide),image.covered,
    rights.read,rights.write⟩
  rw [h.link]
  exact ret

#print axioms Launch.point
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
