import Proofs.BlsFastAggregateVerifyCached.ARMAfterLoop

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


theorem Setup.nonempty (p : Setup l msg dst base g a) (p₂ : Setup l msg dst base g b) (pub : Same l a b) (fit : l.fits) (more : l.table.indices ≠ [])  :
    ∃ e u v, Full base g msg dst a e u ∧ Full base g msg dst b e v ∧
      Outcome l ctx.image.fast a u ∧ Outcome l ctx.image.fast b v ∧ List.length e ≤ loopBound l + (BlsCoreVerifyPoint.ARM64.Stages.instructionBound (g fit) + 57) := by
  have h := p.loop fit more
  have r := p₂.loop fit more
  obtain ⟨e,x,y,ra,rb,k,za,zb⟩ := h.toLoopSite.visit_pair r.toLoopSite pub.sp fit more
    h.table (r.table.change_keys pub.key) (p.valid fit more) (p₂.valid fit more) pub.hits
  rw [pub.key.aggregate_eq,pub.key.visit_eq] at zb
  obtain ⟨f,u,v,qa,qb,oa,ob,nf⟩ := p.after_loop p₂ pub fit more za zb
  exact ⟨e ++ f,u,v,.append (.outer ra) qa,.append (.outer rb) qb,oa,ob,
    by rw [List.length_append];exact Nat.add_le_add k nf⟩

#print axioms Setup.nonempty

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
