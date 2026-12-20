import Proofs.BlsFastAggregateVerifyCached.ARMFull

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}


open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
variable {top : Address} {ctx : Context} {g : l.fits → Grant l.hash ctx top}


theorem Setup.leave (p : Setup l msg dst base g a) (p₂ : Setup l msg dst base g b) (pub : Same l a b) {x y : State}
    (z : Ready l base ctx.image.fast false a x) (w : Ready l base ctx.image.fast false b y) :
    ∃ e u v, Full base g msg dst x e u ∧ Full base g msg dst y e v ∧
      Outcome l ctx.image.fast a u ∧ Outcome l ctx.image.fast b v ∧ List.length e ≤ 17 := by
  obtain ⟨e,len,ra,rb,o₁,o₂⟩ := close_pair p.entry p₂.entry z w pub.link pub.sp
  exact ⟨_,_,_,.wrapper ra,.wrapper rb,o₁,o₂,by omega⟩

theorem Setup.finite_pair (p : Setup l msg dst base g a) (p₂ : Setup l msg dst base g b) (pub : Same l a b) (fit : l.fits) (more : l.table.indices ≠ []) {x y : State} {m : Nat}
    (z : Screened l msg base ctx.image.fast a keys n (traversed l (memory a)) point x) (w : Screened l msg base ctx.image.fast b keys m (traversed l (memory b)) point y)
    (ok : accumulated l (memory a) = some point) (ok' : accumulated l (memory b) = some point)
    (finite : point.isInfinity = false) :
    ∃ e u v, Full base g msg dst x e u ∧ Full base g msg dst y e v ∧
      Outcome l ctx.image.fast a u ∧ Outcome l ctx.image.fast b v ∧ List.length e ≤ BlsCoreVerifyPoint.ARM64.Stages.instructionBound (g fit) + 23 := by
  have h := p.loop fit more
  have r := p₂.loop fit more
  obtain ⟨e,len,ra,rb,ca,cb⟩ := z.core_pair h.toCompareAccess finite r.toCompareAccess w pub.sp
  obtain ⟨log,u,v,nlog,xa,xb,oa,ob⟩ := p.core_pair p₂ pub fit ca cb
  have za := ca.completed p.entry.inputs fit ok finite oa
  have zb := cb.completed p₂.entry.inputs fit ok' finite ob
  obtain ⟨k,f,g',s₁,s₂,r₁,r₂,nk⟩ := p.leave p₂ pub za zb
  refine ⟨(e ++ log) ++ k,f,g',.append (.append (.wrapper ra) (.core (stack a) fit xa)) s₁,
    .append (.append (.wrapper rb) (.core (stack b) fit xb)) s₂,r₁,r₂,?_⟩
  rw [List.length_append,List.length_append,len]
  omega

#print axioms Setup.leave
#print axioms Setup.finite_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
