import Proofs.KzgVerifyImpl.X86PairGrant
import Proofs.BlsCoreVerifyPoint.X86PairResult

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsPairingCheck (Pair)
open Crypto.BlsPairingCheck.X86_64 (Path Outcome)

variable {xs : List Pair}

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

theorem pair_access {e} (_path : Path s auth s e t) : Retained (memory s) (memory t) :=
  Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _

theorem PairInput.finish (p : Entry l arg base fast auth a) (h : PairInput l arg fast base a s xs)
    {e} (path : Path s auth s e t) (out : Crypto.BlsPairingCheck.X86_64.Outcome s t xs) : AtExit l arg base a t := by
  have land := h.arrived.regs
  have f := out.frame
  have v := out.value
  rw [h.buffers_eq,h.stack_eq] at f
  rw [h.buffers_eq,← h.packetEq] at v
  have trail := Trail.pair p.space
    (by change 3688 ≤ 3688;decide) (pair_access path) f
  have body : t.regs.get .rsp = (stack a).body := by
    rw [out.stack,land.sp]
    exact BitVec.sub_add_cancel _ _
  have active : Active l (stack a) t :=
    ⟨body,(out.saved 0).trans land.setup,
      (out.saved 1).trans land.area,
      (out.saved 2).trans land.output,
      (out.saved 3).trans land.pairs,out.live⟩
  have d : AfterCount l (memory s) arg := h.arrived.data
  exact ⟨⟨active,out.link.trans land.link,h.arrived.trail.trans trail⟩,
    h.data.result d.source.commitmentCurve d.source.setupCurve v⟩

open Crypto.BlsPairingCheck.X86_64 (instructionBound)

theorem pairing_pair (p : Entry l arg base hasADX auth a) (q : Entry l arg base hasADX auth b)
    (x : Launched l arg hasADX base a s .pairing) (y : Launched l arg hasADX base b t .pairing)
    (left : PairSite l (stack a) auth s) (rightSite : PairSite l (stack b) auth t)
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ body u v, List.length body ≤ instructionBound 2 ∧
      Path s auth s body u ∧ Path t auth t body v ∧
      Crypto.BlsPairingCheck.X86_64.Outcome s u (packet l (memory s)) ∧ Crypto.BlsPairingCheck.X86_64.Outcome t v (packet l (memory s)) ∧
      AtExit l arg base a u ∧ AtExit l arg base b v := by
  have lft := x.pairInput
  have rgt := y.pairInput
  have eq := lft.data.same rgt.data
  rw [← eq] at rgt
  obtain ⟨u,v,body,k,r,w,o,z⟩ := Crypto.BlsPairingCheck.X86_64.serial (lft.begin p left)
    (rgt.begin q rightSite) (lft.same rgt same) (lft.inputs left) (rgt.inputs rightSite)
  rw [lft.buffers_eq] at k
  exact ⟨body,u,v,k,r,w,o,z,lft.finish p r o,rgt.finish q w z⟩

#print axioms pair_access
#print axioms PairInput.finish
#print axioms pairing_pair

end Crypto.Kzg.VerifyImpl.X86_64.Stages
