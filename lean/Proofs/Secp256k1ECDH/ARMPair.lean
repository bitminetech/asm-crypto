import Proofs.Secp256k1ECDH.ARMPeerTrace

namespace Crypto.Secp256k1.ECDH.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.P256.ModPow.ARM64 (fixedRegisters)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Poly1305.ARM64 (callerLeave)

set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

attribute [local irreducible] LiftX.lift initialKey

theorem validated {base : BitVec 64} {s : State} (c : Initial base s)
    (p : Placement base s) (l : LiftRequirements base s) :
    ∃ t events, LinkedExecution (imagesAt base) s events t ∧ PeerResult base s t ∧ events.length ≤ LiftX.ARM64.stepBound + 26 := by
  obtain ⟨x,events,run,obs,r⟩ := l.run_lift c
  obtain ⟨px,rx⟩ := peer_run c run r
  have bound := lift_bound obs
  exact ⟨_,_,px,rx,peer_bound bound s x⟩

private theorem key_events {base : BitVec 64} {s t x y : State} (cs : Initial base s) (ct : Initial base t)
    (same : PublicInputs s t) {events}
    (left : LinkedExecution (imagesAt base) s events x) (right : LinkedExecution (imagesAt base) t events y)
    (rx : PeerResult base s x) (ry : PeerResult base t y) (pc : x.pc = y.pc) :
    decodedEvents loadKey x = decodedEvents loadKey y := by
  have pub : PublicRegisters [19] x y := by
    refine ⟨pc,by rw [rx.stack,ry.stack,same.stack],?_⟩
    intro i hi
    simp at hi
    subst i
    exact rx.input.trans (same.input.trans ry.input.symm)
  exact flow_trace (fixedRegisters [19] loadKey) (by decide +kernel) pub
    ((load_stage x (peer_reads cs left rx)).live.trans rx.live)
    ((load_stage y (peer_reads ct right ry)).live.trans ry.live)

theorem paired {base : BitVec 64} {s t : State} (cs : Initial base s) (ct : Initial base t)
    (ps : Placement base s) (pt : Placement base t) (ls : LiftRequirements base s) (lt : LiftRequirements base t)
    (ts : TableValues base s) (tt : TableValues base t) (same : PublicInputs s t) :
    ∃ a b events, LinkedExecution (imagesAt base) s events a ∧ LinkedExecution (imagesAt base) t events b := by
  obtain ⟨x,y,events,left,right,rx,ry,bound⟩ := validated_pair cs ct ps pt ls lt same
  have hx := rx.value
  have hy := ry.value
  cases peer : basePoint (initialKey s) with
  | none =>
    have pt' := (congrArg basePoint same.peerBytes).symm.trans peer
    obtain ⟨la,ra⟩ := peer_rejected cs left rx peer
    obtain ⟨lb,rb⟩ := peer_rejected ct right ry pt'
    rw [peer] at hx
    rw [pt'] at hy
    have eq := return_pair cs ct left right (hx.1.trans hy.1.symm) same.stack same.ret
      rx.stack ry.stack ra.pc rb.pc
    rw [← eq] at lb
    exact ⟨_,_,_,la,lb⟩
  | some q =>
    have pt' := (congrArg basePoint same.peerBytes).symm.trans peer
    rw [peer] at hx
    rw [pt'] at hy
    have ke := key_events cs ct same left right rx ry (hx.1.trans hy.1.symm)
    letI : Prefix s := completePrefix s x events q
    letI : Prefix t := completePrefix t y events q
    have a : Entry base s := peer_accepted cs left rx bound peer
    have b : Entry base t := peer_accepted ct right ry bound pt'
    have pub : SamePublic s t := ⟨congrArg (events ++ ·) ke,same.pc,same.stack,same.input,
      same.output,same.ret,same.acceptance⟩
    cases decision : valid (inputValue s) with
    | true => exact accepted_pair a b ts tt ps pt pub decision
    | false =>
      obtain ⟨trace,pa,pb⟩ := rejected_pair a b pub decision
      exact ⟨_,_,trace,pa,pb⟩

end Crypto.Secp256k1.ECDH.ARM64
