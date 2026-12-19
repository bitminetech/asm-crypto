import Proofs.BlsSign.ARMMulCall
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsSkToPk.ARM64 (secretOut)

inductive MulHop (base : Address) : State → List InstructionObservation → State → Prop where
  | run {s t e f} (c : BlsG2Mul.ARM64.Resources (mulBase base))
      (front : LinkedExecution (imageAt base) s e c.cpu)
      (child : MulRun c f t) : MulHop base s (e ++ f) t

theorem multiply_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Advance l base fast a s) (y : Advance l base fast b t)
    (fits : l.fits) (left : MulSupply l base a) (right : MulSupply l base b) (stack : a.sp = b.sp) :
    ∃ u v e, List.length e ≤ 7 + BlsG2Mul.ARM64.stepsBound ∧
      MulHop base s e u ∧ MulHop base t e v ∧
      Multiplied l base fast a u ∧ Multiplied l base fast b v := by
  obtain ⟨e,len,i,j⟩ := x.call_pair p q y left right stack
  obtain ⟨c,ca,one,finish⟩ := x.installed p fits left
  obtain ⟨d,db,two,last⟩ := y.installed q fits right
  rw [← ca] at i
  rw [← db] at j
  obtain ⟨u,v,f,n,k,m⟩ := mul_pair c d (one.same two stack)
  exact ⟨u,v,e++f,by rw [List.length_append,n];exact Nat.add_le_add_right len _,
    .run c i k,.run d j m,finish _ k.effect,last _ m.effect⟩

#print axioms multiply_pair

end Crypto.BlsSign.ARM64.Stages
