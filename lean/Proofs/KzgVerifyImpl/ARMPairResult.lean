import Proofs.KzgVerifyImpl.ARMPairGrant
import Proofs.BlsCoreVerifyPoint.ARMPairResult

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}

open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsPairingCheck (Pair)
open Crypto.BlsPairingCheck.ARM64 (Path Outcome)

variable {xs : List Pair}

theorem pair_access {e} (path : Path s.pc s e t) : Retained (memory s) (memory t) :=
  ⟨funext path.keeps_permissions,Crypto.BlsPairingCheck.ARM64.keep_read path⟩

theorem PairInput.finish (p : Entry l arg base a) (h : PairInput l arg base a s xs)
    {e} (path : Path s.pc s e t) (out : Crypto.BlsPairingCheck.ARM64.Outcome s t xs) : AtExit l arg base a t := by
  have land := h.arrived.regs
  have f := out.frame
  have v := out.value
  rw [h.buffers_eq,h.stack_eq] at f
  rw [h.buffers_eq,← h.packetEq] at v
  have trail := Trail.pair p.space
    (by change 3856 ≤ 3856;decide) (pair_access path) f
  have body : t.sp = (stack a).body := by
    rw [out.abi.stack,land.sp,Stack.child,show (stack a).link = 0 by rfl];simp
  have active : Active l (stack a) t :=
    ⟨body,(congrFun out.abi.nonvolatile 1).trans land.setup,
      (congrFun out.abi.nonvolatile 2).trans land.area,
      (congrFun out.abi.nonvolatile 3).trans land.output,
      (congrFun out.abi.nonvolatile 4).trans land.pairs,out.live⟩
  have d : AfterCount l (memory s) arg := h.arrived.data
  exact ⟨⟨active,out.link.trans land.link,h.arrived.trail.trans trail⟩,
    h.data.result d.source.commitmentCurve d.source.setupCurve v⟩

open Crypto.BlsPairingCheck.ARM64 (instructionBound)

theorem pairing_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (x : Launched l arg base a s .pairing) (y : Launched l arg base b t .pairing)
    (left : PairSite l (stack a) s) (rightSite : PairSite l (stack b) t)
    (same : a.sp = b.sp) :
    ∃ body u v, List.length body ≤ instructionBound 2 ∧
      Path s.pc s body u ∧ Path t.pc t body v ∧
      Crypto.BlsPairingCheck.ARM64.Outcome s u (packet l (memory s)) ∧ Crypto.BlsPairingCheck.ARM64.Outcome t v (packet l (memory s)) ∧
      AtExit l arg base a u ∧ AtExit l arg base b v := by
  have lft := x.pairInput
  have rgt := y.pairInput
  have eq := lft.data.same rgt.data
  rw [← eq] at rgt
  obtain ⟨u,v,body,k,r,w,o,z⟩ := Crypto.BlsPairingCheck.ARM64.serial (lft.begin p left)
    (rgt.begin q rightSite) (lft.same rgt same) (lft.inputs left) (rgt.inputs rightSite)
  rw [lft.buffers_eq] at k
  exact ⟨body,u,v,k,r,w,o,z,lft.finish p r o,rgt.finish q w z⟩

#print axioms pair_access
#print axioms PairInput.finish
#print axioms pairing_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
