import Proofs.BlsSign.RISCVMulCall
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)

inductive MulHop (base : Address) : CPU → List (List Access) → CPU → Prop where
  | run {s t e f} (c : BlsG2Mul.Standard.RISCV64.Resources (mulBase base))
      (front : Replay base s e c.cpu)
      (child : MulRun c f t) : MulHop base s (e ++ f) t

theorem multiply_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Advance l base a s) (y : Advance l base b t)
    (fits : l.fits) (left : MulSupply l base a) (right : MulSupply l base b) (stack : a.reg 2 = b.reg 2) :
    ∃ u v e, List.length e ≤ 7 + BlsG2Mul.Standard.RISCV64.stepsBound ∧
      MulHop base s e u ∧ MulHop base t e v ∧
      Multiplied l base a u ∧ Multiplied l base b v := by
  obtain ⟨e,len,i,j⟩ := x.call_pair p q y left right stack
  obtain ⟨c,ca,one,finish⟩ := x.installed p fits left
  obtain ⟨d,db,two,last⟩ := y.installed q fits right
  rw [← ca] at i
  rw [← db] at j
  obtain ⟨u,v,f,n,k,m⟩ := mul_pair c d (one.same two stack)
  exact ⟨u,v,e++f,by rw [List.length_append,n];exact Nat.add_le_add_right len _,
    .run c i k,.run d j m,finish _ k.effect,last _ m.effect⟩

#print axioms multiply_pair

end Crypto.BlsSign.RISCV64.Stages
