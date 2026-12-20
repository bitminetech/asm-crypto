import Proofs.BlsFastAggregateVerifyCached.X86Full

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}


open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
variable {top : Address} {ctx : Context} {g : l.fits → Grant l.hash ctx top}


theorem Setup.leave (p : Setup l msg dst base auth g a) (p₂ : Setup l msg dst base auth g b) (pub : Same l a b) {x y : Cpu}
    (z : Ready l base false a x) (w : Ready l base false b y) :
    ∃ e u v, Full base auth g msg dst x e u ∧ Full base auth g msg dst y e v ∧
      Outcome l a u ∧ Outcome l b v ∧ List.length e ≤ 17 := by
  obtain ⟨e,len,ra,rb,o₁,o₂⟩ := close_pair p.entry p₂.entry z w pub.sp
  exact ⟨_,_,_,.wrapper (.wrapper ra),.wrapper (.wrapper rb),o₁,o₂,by omega⟩

theorem Setup.finite_pair (p : Setup l msg dst base auth g a) (p₂ : Setup l msg dst base auth g b) (pub : Same l a b) (fit : l.fits) (more : l.table.indices ≠ []) {x y : Cpu} {m : Nat}
    (z : Screened l msg base a keys n (traversed l (memory a)) point x) (w : Screened l msg base b keys m (traversed l (memory b)) point y)
    (ok : accumulated l (memory a) = some point) (ok' : accumulated l (memory b) = some point)
    (finite : point.isInfinity = false) :
    ∃ e u v, Full base auth g msg dst x e u ∧ Full base auth g msg dst y e v ∧
      Outcome l a u ∧ Outcome l b v ∧ List.length e ≤ BlsCoreVerifyPoint.X86_64.Stages.instructionBound (g fit) + 23 := by
  have h := p.loop fit more
  have r := p₂.loop fit more
  obtain ⟨e,len,ra,rb,ca,cb⟩ := z.core_pair h.toCallAccess finite r.toCallAccess w pub.sp
  obtain ⟨log,u,v,nlog,xa,xb,oa,ob⟩ := p.core_pair p₂ pub fit ca cb
  have za := ca.completed p.entry.inputs fit ok finite oa
  have zb := cb.completed p₂.entry.inputs fit ok' finite ob
  obtain ⟨k,f,g',s₁,s₂,r₁,r₂,nk⟩ := p.leave p₂ pub za zb
  refine ⟨(e ++ log) ++ k,f,g',.append (.append (.wrapper ra) (.core (stack a) fit
      (ca.core_setup p.entry.inputs fit p.entry.data (p.core fit ca)).entry xa)) s₁,
    .append (.append (.wrapper rb) (.core (stack b) fit
      (cb.core_setup p₂.entry.inputs fit p₂.entry.data (p₂.core fit cb)).entry xb)) s₂,r₁,r₂,?_⟩
  rw [List.length_append,List.length_append,len]
  omega

#print axioms Setup.leave
#print axioms Setup.finite_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
