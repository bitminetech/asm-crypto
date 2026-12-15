import Proofs.P256ECDH.RISCVPrefix
import Proofs.P256ECDH.RISCVAcceptPair

namespace Crypto.P256.ECDH.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.P256.PointLoad.RISCV64 (Resources clipped Native OrdinaryReturn)
open Crypto.P256.PointMul.RISCV64 (dataEvents observations_length restore_public restoreCode)
open Crypto.P256.PublicKey (valid)

set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

private theorem load_pair {base : Addr} {s t : CPU} (cs : Initial base s) (ct : Initial base t)
    (same : PublicInputs s t) (a b : Resources (loadBase base))
    (ha : a.cpu = loadStart s) (hb : b.cpu = loadStart t) :
    PointLoad.RISCV64.SamePublic (clipped a) (clipped b) := by
  have l := load_started cs
  have r := load_started ct
  have stack : s.reg 2 = t.reg 2 := same.stack
  refine ⟨?_,?_,?_,?_,?_⟩
  · change a.cpu.reg 10 = b.cpu.reg 10
    rw [ha,hb,l.peer,r.peer]
    exact same.peer
  · change a.cpu.reg 11 = b.cpu.reg 11
    rw [ha,hb,l.target,r.target,stack]
  · change a.cpu.reg 2 = b.cpu.reg 2
    rw [ha,hb,l.sp,r.sp,stack]
  · change a.cpu.reg 1 = b.cpu.reg 1
    rw [ha,hb,l.link,r.link]
  · change initialKey (clipped a).cpu = initialKey (clipped b).cpu
    rw [clipped_key,clipped_key,ha,hb,key_same cs,key_same ct,same.bytes]

private theorem after_loader {base : Addr} {s : CPU} (c : Initial base s)
    (a : Resources (loadBase base)) (ha : a.cpu = loadStart s) {events out}
    (path : Native (clipped a) (clipped a).cpu events out)
    (ret : OrdinaryReturn (clipped a) out) :
    ∃ t, Replay (imagesAt base) s (peerEvents s events t) (execute peerGate t) ∧
      PeerResult base s (execute peerGate t) ∧ t.pc = base + 42#64 := by
  obtain ⟨t,run,res⟩ := restore_peer a path ret
  rw [ha] at run res
  exact ⟨t,peer_run c run res⟩

theorem validated_pair {base : Addr} {s t : CPU} (cs : Initial base s) (ct : Initial base t)
    (same : PublicInputs s t) :
    ∃ x y events, Replay (imagesAt base) s events x ∧ Replay (imagesAt base) t events y ∧
      PeerResult base s x ∧ PeerResult base t y ∧ events.length ≤ 2721 := by
  obtain ⟨a,ha⟩ := resources cs
  obtain ⟨b,hb⟩ := resources ct
  obtain ⟨events,u,v,left,right,ru,rv,bound⟩ :=
    PointLoad.RISCV64.paired (load_pair cs ct same a b ha hb)
  obtain ⟨x,px,rx,xpc⟩ := after_loader cs a ha left ru
  obtain ⟨y,py,ry,ypc⟩ := after_loader ct b hb right rv
  have branchTrace : observations peerGate x = observations peerGate y :=
    fragment_public (peer_checked 0) (xpc.trans ypc.symm) (by change ([] : List Access) = []; rfl)
  have eq : peerEvents s events x = peerEvents t events y := by
    unfold peerEvents
    rw [start_public same,branchTrace]
  rw [← eq] at py
  refine ⟨_,_,_,px,py,rx,ry,?_⟩
  simp only [peerEvents,List.length_append,observations_length]
  change 20 + events.length + 1 ≤ 2721
  omega

theorem validated {base : Addr} {s : CPU} (c : Initial base s) :
    ∃ t events, Replay (imagesAt base) s events t ∧ PeerResult base s t ∧ events.length ≤ 2721 := by
  obtain ⟨t,_,events,path,_,h,_,bound⟩ := validated_pair c c ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨t,events,path,h,bound⟩

theorem paired {base : Addr} {s t : CPU} (cs : Initial base s) (ct : Initial base t)
    (same : PublicInputs s t)
    (paddingS : ∀ r : PointAffine.RISCV64.PowerImage,
      s.mem.canExec (codeRegion base (.affine (.leaf r))).base (codeRegion base (.affine (.leaf r))).bytes = true)
    (paddingT : ∀ r : PointAffine.RISCV64.PowerImage,
      t.mem.canExec (codeRegion base (.affine (.leaf r))).base (codeRegion base (.affine (.leaf r))).bytes = true) :
    ∃ a b trace, Replay (imagesAt base) s trace a ∧ Replay (imagesAt base) t trace b := by
  obtain ⟨x,y,events,left,right,rx,ry,bound⟩ := validated_pair cs ct same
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

end Crypto.P256.ECDH.RISCV64
