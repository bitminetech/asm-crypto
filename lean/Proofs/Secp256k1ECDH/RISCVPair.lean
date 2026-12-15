import Proofs.Secp256k1ECDH.RISCVLiftPair
import Proofs.Secp256k1ECDH.RISCVPrefix
import Proofs.Secp256k1ECDH.RISCVAcceptPair

namespace Crypto.Secp256k1.ECDH.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.Secp256k1.PointMul.RISCV64 (dataEvents observations_length restore_public restoreCode)
open Crypto.Secp256k1.PublicKey (valid)

set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

attribute [local irreducible] LiftX.lift initialKey

theorem validated_pair {base : Addr} {s t : CPU} (cs : Initial base s) (ct : Initial base t)
    (ls : LiftRequirements base s) (lt : LiftRequirements base t) (same : PublicInputs s t) :
    ∃ x y events, Replay (imagesAt base) s events x ∧ Replay (imagesAt base) t events y ∧
      PeerResult base s x ∧ PeerResult base t y ∧ events.length ≤ LiftX.RISCV64.stepBound + 72 := by
  obtain ⟨x,events,left,obs,ru⟩ := ls.run_lift cs
  obtain ⟨y,other,right,obs2,rv⟩ := lt.run_lift ct
  have bound := lift_bound obs
  have eqTrace := lift_run_public ls lt cs ct same.stack same.peer same.bytes obs obs2
  subst other
  obtain ⟨px,rx,xpc⟩ := peer_run cs left ru
  obtain ⟨py,ry,ypc⟩ := peer_run ct right rv
  have branchTrace : observations peerGate x = observations peerGate y :=
    fragment_public (peer_checked 0) (xpc.trans ypc.symm) (by change ([] : List Access) = []; rfl)
  have eq : peerEvents s events x = peerEvents t events y := by
    unfold peerEvents
    rw [start_public same,branchTrace]
  rw [← eq] at py
  refine ⟨_,_,_,px,py,rx,ry,?_⟩
  simp only [peerEvents,List.length_append,observations_length]
  change 20 + events.length + 1 ≤ LiftX.RISCV64.stepBound + 72
  omega

theorem validated {base : Addr} {s : CPU} (c : Initial base s) (l : LiftRequirements base s) :
    ∃ t events, Replay (imagesAt base) s events t ∧ PeerResult base s t ∧ events.length ≤ LiftX.RISCV64.stepBound + 72 := by
  obtain ⟨t,_,events,path,_,h,_,bound⟩ := validated_pair c c l l ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨t,events,path,h,bound⟩

theorem paired {base : Addr} {s t : CPU} (cs : Initial base s) (ct : Initial base t)
    (ls : LiftRequirements base s) (lt : LiftRequirements base t) (same : PublicInputs s t)
    (paddingS : ∀ r : PointAffine.RISCV64.PowerImage,
      s.mem.canExec (codeRegion base (.affine (.leaf r))).base (codeRegion base (.affine (.leaf r))).bytes = true)
    (paddingT : ∀ r : PointAffine.RISCV64.PowerImage,
      t.mem.canExec (codeRegion base (.affine (.leaf r))).base (codeRegion base (.affine (.leaf r))).bytes = true) :
    ∃ a b trace, Replay (imagesAt base) s trace a ∧ Replay (imagesAt base) t trace b := by
  obtain ⟨x,y,events,left,right,rx,ry,bound⟩ := validated_pair cs ct ls lt same
  have hx := rx.value
  have hy := ry.value
  cases peer : basePoint (initialKey s) with
  | none =>
    have pt := (congrArg basePoint same.bytes).symm.trans peer
    obtain ⟨la,_⟩ := peer_rejected cs left rx peer
    obtain ⟨lb,_⟩ := peer_rejected ct right ry pt
    rw [peer] at hx
    rw [pt] at hy
    have eq := restore_public (hx.1.trans hy.1.symm)
      (rx.sp.trans ((congrArg (· - 400#64) same.stack).trans ry.sp.symm))
    rw [← eq] at lb
    exact ⟨_,_,_,la,lb⟩
  | some q =>
    have pt := (congrArg basePoint same.bytes).symm.trans peer
    rw [peer] at hx
    rw [pt] at hy
    have ke := key_public (hx.1.trans hy.1.symm) (rx.input.trans (same.input.trans ry.input.symm))
    letI : Prefix s := completePrefix s x events q
    letI : Prefix t := completePrefix t y events q
    have a : Invocation base s := peer_accepted cs left rx bound peer
    have b : Invocation base t := peer_accepted ct right ry bound pt
    have pub : SamePublic s t := ⟨same,congrArg (events ++ ·) ke⟩
    cases decision : valid (inputValue s) with
    | true =>
      obtain ⟨_,_,trace,pa,pb,_,_⟩ := accepted_pair a b pub decision paddingS paddingT
      exact ⟨_,_,trace,pa,pb⟩
    | false =>
      obtain ⟨pa,_⟩ := rejected_replay a decision
      obtain ⟨pb,_⟩ := rejected_replay b (same.acceptance.symm.trans decision)
      have tr := rejection_public a b pub decision
      have sameB : Replay (imagesAt base) t (rejectedEvents s) (rejected t) := tr.symm ▸ pb
      exact ⟨_,_,rejectedEvents s,pa,sameB⟩

end Crypto.Secp256k1.ECDH.RISCV64
