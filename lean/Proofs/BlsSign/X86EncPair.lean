import Proofs.BlsSign.X86EncRun
import Proofs.BlsSign.X86EncResult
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

structure EncSupply (l : Layout) (base : Address) (auth : Authority) (a : Cpu) : Prop where
  target : canonical (compressBase hasADX base) = true
  push : Push auth a
  install : ∀ s, View l a s → EncArgs l base hasADX a s →
    BlsG2Mul.Canonical (byteView s.mem) l.product → EncInstalled hasADX (compressBase hasADX base) auth s

theorem Multiplied.call_pair (p : Entry l msg dst base hasADX ra a) (q : Entry l msg dst base hasADX rb b)
    (x : Multiplied l base a s) (y : Multiplied l base b t)
    (left : EncSupply l base ra a) (right : EncSupply l base rb b) (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e ≤ 7 ∧ LinkedReplay (profileWrapperFamily hasADX base) ra s e (entered hasADX .compress s) ∧
      LinkedReplay (profileWrapperFamily hasADX base) rb t e (entered hasADX .compress t) := by
  have same : s.regs.get .rsp = t.regs.get .rsp :=
    x.exit.stack.trans ((congrArg (· - 88#64) stack).trans y.exit.stack.symm)
  obtain ⟨e,i,j,n⟩ := invoke_paired .compress x.pc y.pc x.exit.live y.exit.live same
    (p.image _ x.view) (q.image _ y.view) p.code q.code
    ((left.push.at_stack x.exit.stack).invoke _ x.pc x.exit.live p.code)
    ((right.push.at_stack y.exit.stack).invoke _ y.pc y.exit.live q.code)
  exact ⟨e,by omega,i,j⟩

theorem Multiplied.installed (p : Entry l msg dst base hasADX ra a) (x : Multiplied l base a s)
    (fits : l.fits) (left : EncSupply l base ra a) :
    EncInstalled hasADX (compressBase hasADX base) ra (entered hasADX .compress s) ∧
    EncArgs l base hasADX a (entered hasADX .compress s) ∧
    ∀ t, CompressEffect (entered hasADX .compress s) t → Signed l base a t := by
  have e := entered_effect .compress x.pc x.exit.live left.target
  have r := (x.ready p.inputs.room fits e).1
  exact ⟨left.install _ r.view r.args r.product.canonical,r.args,
    fun _ h => x.signed p fits e h⟩

inductive EncHop (base : Address) (auth : Authority) : Cpu → List Event → Cpu → Prop where
  | run {s t u e f}
      (front : LinkedReplay (profileWrapperFamily hasADX base) auth s e u)
      (child : EncRun hasADX (compressBase hasADX base) auth u f t) :
      EncHop base auth s (e ++ f) t

theorem encode_pair (p : Entry l msg dst base hasADX ra a) (q : Entry l msg dst base hasADX rb b)
    (x : Multiplied l base a s) (y : Multiplied l base b t)
    (fits : l.fits) (left : EncSupply l base ra a) (right : EncSupply l base rb b) (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ u v e, List.length e ≤ 7 + compressBound ∧
      EncHop base ra s e u ∧ EncHop base rb t e v ∧
      Signed l base a u ∧ Signed l base b v := by
  obtain ⟨e,len,i,j⟩ := x.call_pair p q y left right stack
  obtain ⟨c,one,finish⟩ := x.installed p fits left
  obtain ⟨d,two,last⟩ := y.installed q fits right
  obtain ⟨u,v,f,n,k,m⟩ := one.paired two c d stack
  exact ⟨u,v,e++f,by rw [List.length_append];exact Nat.add_le_add len n,
    .run i k,.run j m,finish _ k.effect,last _ m.effect⟩

#print axioms Multiplied.call_pair
#print axioms Multiplied.installed
#print axioms encode_pair

end Crypto.BlsSign.X86_64.Stages
