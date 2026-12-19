import Proofs.BlsSign.X86MulCall
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
variable {auth : Authority}
variable {ra rb : Authority}
open Crypto.BlsSkToPk.X86_64 (secretOut)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

inductive MulHop (base : Address) (auth : Authority) : Cpu → List Event → Cpu → Prop where
  | run {s t e f} (c : BlsG2Mul.Standard.X86_64.Resources (mulBase hasADX base))
      (rights : c.authority = auth) (front : LinkedReplay (profileWrapperFamily hasADX base) auth s e c.cpu)
      (child : MulRun c f t) : MulHop base auth s (e ++ f) t

theorem multiply_pair (p : Entry l msg dst base hasADX ra a) (q : Entry l msg dst base hasADX rb b)
    (x : Advance l base a s) (y : Advance l base b t)
    (fits : l.fits) (left : MulSupply l base ra a) (right : MulSupply l base rb b) (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ u v e, List.length e ≤ 7 + BlsG2Mul.Standard.X86_64.stepsBound ∧
      MulHop base ra s e u ∧ MulHop base rb t e v ∧
      Multiplied l base a u ∧ Multiplied l base b v := by
  obtain ⟨e,len,i,j⟩ := x.call_pair p q y left right stack
  obtain ⟨c,ca,raEq,one,finish⟩ := x.installed p fits left
  obtain ⟨d,db,rbEq,two,last⟩ := y.installed q fits right
  rw [← ca] at i
  rw [← db] at j
  obtain ⟨u,v,f,n,k,m⟩ := mul_pair c d (one.same two stack)
  exact ⟨u,v,e++f,by rw [List.length_append,n];exact Nat.add_le_add_right len _,
    .run c raEq i k,.run d rbEq j m,finish _ k.effect,last _ m.effect⟩

#print axioms multiply_pair

end Crypto.BlsSign.X86_64.Stages
