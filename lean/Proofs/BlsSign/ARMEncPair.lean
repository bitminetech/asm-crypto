import Proofs.BlsSign.ARMEncRun
import Proofs.BlsSign.ARMEncResult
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

structure EncSupply (l : Layout) (base : Address) (a : State) : Prop where
  install : ∀ s, View l a s → EncArgs l base a s →
    BlsG2Mul.Canonical s.mem l.product → EncInstalled (compressBase base) s

theorem Multiplied.call_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Multiplied l base fast a s) (y : Multiplied l base fast b t)
    (_left : EncSupply l base a) (_right : EncSupply l base b) (stack : a.sp = b.sp) :
    ∃ e, List.length e ≤ 7 ∧ LinkedExecution (imageAt base) s e (entered .compress s) ∧
      LinkedExecution (imageAt base) t e (entered .compress t) := by
  have same : s.sp = t.sp :=
    x.exit.stack.trans ((congrArg (· - 128#64) stack).trans y.exit.stack.symm)
  obtain ⟨e,n,i,j⟩ := invoke_paired .compress x.pc y.pc x.exit.live y.exit.live same
    (p.image _ x.view) (q.image _ y.view)
  exact ⟨e,by omega,i,j⟩

theorem Multiplied.installed (p : Entry l msg dst base a) (x : Multiplied l base fast a s)
    (fits : l.fits) (left : EncSupply l base a) :
    EncInstalled (compressBase base) (entered .compress s) ∧
    EncArgs l base a (entered .compress s) ∧
    ∀ t, CompressEffect (entered .compress s) t → Signed l base fast a t := by
  have e := entered_effect .compress base s x.pc
  have r := (x.ready p.inputs.room fits e).1
  exact ⟨left.install _ r.view r.args r.product.canonical,r.args,
    fun _ h => x.signed p fits e rfl h⟩

inductive EncHop (base : Address) : State → List InstructionObservation → State → Prop where
  | run {s t u e f}
      (front : LinkedExecution (imageAt base) s e u)
      (child : EncRun (compressBase base) u f t) :
      EncHop base s (e ++ f) t

theorem encode_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Multiplied l base fast a s) (y : Multiplied l base fast b t)
    (fits : l.fits) (left : EncSupply l base a) (right : EncSupply l base b) (stack : a.sp = b.sp) :
    ∃ u v e, List.length e ≤ 7 + compressBound ∧
      EncHop base s e u ∧ EncHop base t e v ∧
      Signed l base fast a u ∧ Signed l base fast b v := by
  obtain ⟨e,len,i,j⟩ := x.call_pair p q y left right stack
  obtain ⟨c,one,finish⟩ := x.installed p fits left
  obtain ⟨d,two,last⟩ := y.installed q fits right
  obtain ⟨u,v,f,n,k,m⟩ := one.paired two c d stack
  exact ⟨u,v,e++f,by rw [List.length_append];exact Nat.add_le_add len n,
    .run i k,.run j m,finish _ k.effect,last _ m.effect⟩

#print axioms Multiplied.call_pair
#print axioms Multiplied.installed
#print axioms encode_pair

end Crypto.BlsSign.ARM64.Stages
