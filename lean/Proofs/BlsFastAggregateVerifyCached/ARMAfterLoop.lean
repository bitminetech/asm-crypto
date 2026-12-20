import Proofs.BlsFastAggregateVerifyCached.ARMPass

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


theorem Setup.after_scan (p : Setup l msg dst base g a) (p₂ : Setup l msg dst base g b) (pub : Same l a b) (fit : l.fits) (more : l.table.indices ≠ []) {x y : State} {m : Nat}
    (z : Screened l msg base ctx.image.fast a keys n (traversed l (memory a)) point x) (w : Screened l msg base ctx.image.fast b keys m (traversed l (memory b)) point y)
    (ok : accumulated l (memory a) = some point) (ok' : accumulated l (memory b) = some point) :
    ∃ e u v, Full base g msg dst x e u ∧ Full base g msg dst y e v ∧
      Outcome l ctx.image.fast a u ∧ Outcome l ctx.image.fast b v ∧ List.length e ≤ BlsCoreVerifyPoint.ARM64.Stages.instructionBound (g fit) + 23 := by
  cases finite : point.isInfinity with
  | false => exact p.finite_pair p₂ pub fit more z w ok ok' finite
  | true =>
    obtain ⟨e,u,v,ra,rb,o₁,o₂,k⟩ := p.leave p₂ pub
      (z.cancelled fit ok finite) (w.cancelled fit ok' finite)
    exact ⟨_,_,_,ra,rb,o₁,o₂,by omega⟩

theorem Setup.after_loop (p : Setup l msg dst base g a) (p₂ : Setup l msg dst base g b) (pub : Same l a b) (fit : l.fits) (more : l.table.indices ≠ []) {x y : State}
    (z : Finished l msg base ctx.image.fast a keys (accumulated l (memory a)) (traversed l (memory a)) x)
    (w : Finished l msg base ctx.image.fast b keys (accumulated l (memory b)) (traversed l (memory b)) y) :
    ∃ e u v, Full base g msg dst x e u ∧ Full base g msg dst y e v ∧
      Outcome l ctx.image.fast a u ∧ Outcome l ctx.image.fast b v ∧ List.length e ≤ BlsCoreVerifyPoint.ARM64.Stages.instructionBound (g fit) + 57 := by
  have same : accumulated l (memory a) = accumulated l (memory b) := pub.key.aggregate_eq
  cases ok : accumulated l (memory a) with
  | none =>
    have ok' := same.symm.trans ok
    rw [ok] at z
    rw [ok'] at w
    obtain ⟨e,u,v,ra,rb,o₁,o₂,k⟩ := p.leave p₂ pub
      (z.invalid fit ok) (w.invalid fit ok')
    exact ⟨_,_,_,ra,rb,o₁,o₂,by omega⟩
  | some point =>
    have ok' := same.symm.trans ok
    rw [ok] at z
    rw [ok'] at w
    have h := p.loop fit more
    have r := p₂.loop fit more
    obtain ⟨e,k,ra,rb,⟨n,za⟩,⟨m,zb⟩⟩ := h.pair r pub.sp z w
    obtain ⟨f,u,v,pa,pb,o₁,o₂,nf⟩ := p.after_scan p₂ pub fit more za zb ok ok'
    refine ⟨e ++ f,u,v,.append (.wrapper ra) pa,.append (.wrapper rb) pb,o₁,o₂,?_⟩
    rw [List.length_append,k]
    omega

#print axioms Setup.after_scan
#print axioms Setup.after_loop

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
