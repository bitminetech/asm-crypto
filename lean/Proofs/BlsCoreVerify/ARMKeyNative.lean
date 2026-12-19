import Proofs.BlsCoreVerify.ARMKeySite
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsKeyValidatePoint.ARM64 (SerialResult)

open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

abbrev KeyRun (addr : Address) (s : State) (e : List InstructionObservation) (t : State) :=
  LinkedExecution (BlsKeyValidatePoint.ARM64.imageAt addr) s e t

theorem Arrived.verified (p : Entry l msg dst base a) (h : Arrived l msg base a s .validate)
    (ok : Checked l (wire l (memory a)) (memory s)) {e}
    (run : KeyRun (keyBase base) s e t) (r : SerialResult s t) :
    KeyDecision l msg base a t := by
  have ret : ReturnedTo s t := ⟨r.pc,r.stackRestored,r.saved 2,r.saved 3,r.saved 4,r.saved 5,r.saved 6,r.live⟩
  refine h.judge p ok ret ⟨by change 2640 ≤ 3856;decide,linked_retained run,?_⟩ ?_ ?_
  · intro ptr free away
    refine r.frame ptr ?_ (.inr ?_)
    · rw [BlsKeyValidatePoint.ARM64.stack,h.landing.sp]
      exact free
    · rw [BlsKeyValidatePoint.ARM64.outputPoint,h.landing.actual.2]
      exact away
  · rw [r.status,h.key_bytes p]
  · intro pt yes
    have val := r.output pt (by rw [h.key_bytes p];exact yes)
    change BlsG1Double.readPoint (memory t) (s.readReg64 .x1) = pt at val
    rw [h.landing.actual.2] at val
    exact val

theorem Entry.validate (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (hs : Progress l msg base a s CallSite.validate.start) (ht : Progress l msg base b t CallSite.validate.start)
    (ok : Checked l (wire l (memory a)) (memory s)) (ok' : Checked l (wire l (memory b)) (memory t))
    (left : KeySite (keyBase base) (entered .validate s)) (rightSite : KeySite (keyBase base) (entered .validate t))
    (same : (a.sp) = (b.sp)) (key : publicKey l (memory a) = publicKey l (memory b)) :
    ∃ front body back sa sb u v, List.length front ≤ 6 ∧
      List.length body ≤ Crypto.BlsKeyValidatePoint.ARM64.instructionBound ∧ List.length back ≤ 2 ∧
      LinkedExecution (imageAt base) s front (entered .validate s) ∧ LinkedExecution (imageAt base) t front (entered .validate t) ∧
      KeyRun (keyBase base) (entered .validate s) body sa ∧
      KeyRun (keyBase base) (entered .validate t) body sb ∧
      LinkedExecution (imageAt base) sa back u ∧ LinkedExecution (imageAt base) sb back v ∧
      AfterKey l msg base a u (keyAccepted l a) ∧ AfterKey l msg base b v (keyAccepted l a) := by
  obtain ⟨front,n,i,j⟩ := hs.jump_pair p q .validate ht same
  obtain ⟨x,aok⟩ := arrive_key p hs ok
  obtain ⟨y,bok⟩ := arrive_key q ht ok'
  have pub := key_public p q x y same key
  obtain ⟨sa,sb,body,lft,rgt,m,r1,r2⟩ := Crypto.BlsKeyValidatePoint.ARM64.paired_serial
    (x.key_call p left) (y.key_call q rightSite) pub
  have g := x.verified p aok lft r1
  have h := y.verified q bok rgt r2
  obtain ⟨back,u,v,k,r,w,lok,rok⟩ := key_routes p q g h same key
  exact ⟨front,body,back,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,lok,rok⟩

#print axioms Arrived.verified
#print axioms Entry.validate

end Crypto.BlsCoreVerify.ARM64.Stages
