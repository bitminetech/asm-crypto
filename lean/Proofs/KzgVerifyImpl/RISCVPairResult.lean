import Proofs.KzgVerifyImpl.RISCVPairGrant
import Proofs.BlsCoreVerifyPoint.RISCVPairResult

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : CPU}

open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsPairingCheck (Pair)
open Crypto.BlsPairingCheck.RISCV64 (Path Outcome)

variable {xs : List Pair}


open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

theorem readable_span {m n : Arm64.Memory}
    (single : ∀ p, m.canRead p 1 = true → n.canRead p 1 = true) :
    ∀ p k, m.canRead p k = true → n.canRead p k = true := by
  intro p k
  induction k generalizing p with
  | zero => intro; rfl
  | succ k ih =>
    intro h
    have split (u : Arm64.Memory) :
        u.canRead p (k+1) = true ↔ u.canRead p 1 = true ∧ u.canRead (p+1#64) k = true := by
      simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,Bool.and_eq_true]
      tauto
    obtain ⟨x,y⟩ := (split m).mp h
    exact (split n).mpr ⟨single _ x,ih _ y⟩

theorem pair_access {e} (path : Path s sc s e t) : Retained (memory s) (memory t) :=
  ⟨funext path.permissions,readable_span path.read⟩

theorem PairInput.finish (p : Entry l arg base a) (h : PairInput l arg base a s xs)
    {e} (path : Path s sc s e t) (out : Crypto.BlsPairingCheck.RISCV64.Outcome s t xs) : AtExit l arg base a t := by
  have land := h.arrived.regs
  have f := out.frame
  have v := out.value
  rw [h.buffers_eq,h.stack_eq] at f
  rw [h.buffers_eq,← h.packetEq] at v
  have trail := Trail.pair p.space
    (by change 3952 ≤ 3952;decide) (pair_access path) f
  have body : t.reg 2#5 = (stack a).body := by
    rw [show t.reg 2#5 = s.reg 2#5 from out.stack,land.sp,Stack.child,show (stack a).link = 0 by rfl];simp
  have active : Active l (stack a) t :=
    ⟨body,(out.saved 2).trans land.setup,
      (out.saved 3).trans land.area,
      (out.saved 4).trans land.output,
      (out.saved 5).trans land.pairs⟩
  have d : AfterCount l (memory s) arg := h.arrived.data
  exact ⟨⟨active,out.link.trans land.link,h.arrived.trail.trans trail⟩,
    h.data.result d.source.commitmentCurve d.source.setupCurve v⟩

open Crypto.BlsPairingCheck.RISCV64 (instructionBound)

theorem pairing_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (x : Launched l arg base a s .pairing) (y : Launched l arg base b t .pairing)
    (left : PairSite l (stack a) sc s) (rightSite : PairSite l (stack b) sc t)
    (same : a.reg 2#5 = b.reg 2#5) :
    ∃ body u v, List.length body ≤ instructionBound 2 ∧
      Path s sc s body u ∧ Path t sc t body v ∧
      Crypto.BlsPairingCheck.RISCV64.Outcome s u (packet l (memory s)) ∧ Crypto.BlsPairingCheck.RISCV64.Outcome t v (packet l (memory s)) ∧
      AtExit l arg base a u ∧ AtExit l arg base b v := by
  have lft := x.pairInput
  have rgt := y.pairInput
  have eq := lft.data.same rgt.data
  rw [← eq] at rgt
  obtain ⟨u,v,body,k,r,w,o,z⟩ := Crypto.BlsPairingCheck.RISCV64.serial (lft.begin p left)
    (rgt.begin q rightSite) (lft.same rgt same) (lft.inputs left) (rgt.inputs rightSite)
  rw [lft.buffers_eq] at k
  exact ⟨body,u,v,k,r,w,o,z,lft.finish p r o,rgt.finish q w z⟩

#print axioms readable_span
#print axioms pair_access
#print axioms PairInput.finish
#print axioms pairing_pair

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
