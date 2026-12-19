import Proofs.BlsSign.RISCVEncRun
import Proofs.BlsSign.RISCVEncResult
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

structure EncSupply (l : Layout) (base : Address) (a : CPU) : Prop where
  install : ∀ s, View l a s → EncArgs l base a s →
    BlsG2Mul.Canonical s.mem l.product → EncInstalled (compressBase base) s

theorem Multiplied.call_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Multiplied l base a s) (y : Multiplied l base b t)
    (_left : EncSupply l base a) (_right : EncSupply l base b) (_stack : a.reg 2 = b.reg 2) :
    ∃ e, List.length e ≤ 7 ∧ Replay base s e (entered .compress base s) ∧
      Replay base t e (entered .compress base t) := by
  exact invoke_paired .compress s t x.pc y.pc (p.image _ x.view) (q.image _ y.view)
    (p.code _ x.view) (q.code _ y.view)

theorem Multiplied.installed (p : Entry l msg dst base a) (x : Multiplied l base a s)
    (fits : l.fits) (left : EncSupply l base a) :
    EncInstalled (compressBase base) (entered .compress base s) ∧
    EncArgs l base a (entered .compress base s) ∧
    ∀ t, CompressEffect (entered .compress base s) t → Signed l base a t := by
  have e := entered_effect .compress base s
  have r := (x.ready p.inputs.room fits e).1
  exact ⟨left.install _ r.view r.args r.product.canonical,r.args,
    fun _ h => x.signed p fits e h⟩

inductive EncHop (base : Address) : CPU → List (List Access) → CPU → Prop where
  | run {s t u e f}
      (front : Replay base s e u)
      (child : EncRun (compressBase base) u f t) :
      EncHop base s (e ++ f) t

theorem encode_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Multiplied l base a s) (y : Multiplied l base b t)
    (fits : l.fits) (left : EncSupply l base a) (right : EncSupply l base b) (stack : a.reg 2 = b.reg 2) :
    ∃ u v e, List.length e ≤ 7 + compressBound ∧
      EncHop base s e u ∧ EncHop base t e v ∧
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

end Crypto.BlsSign.RISCV64.Stages
