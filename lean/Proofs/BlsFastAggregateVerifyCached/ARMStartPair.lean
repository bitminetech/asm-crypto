import Proofs.BlsFastAggregateVerifyCached.ARMStart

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

open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable (h : Launch l msg dst base a) (q : Launch l msg dst base b)
  (sp : a.sp = b.sp) (fit : l.fits) (more : l.table.indices ≠ [])

include h q sp fit more

theorem Launch.paired :
    ∃ e, List.length e = 46 ∧ LinkedExecution (imageAt base) a e (seeded a) ∧
      LinkedExecution (imageAt base) b e (seeded b) := by
  have st : (stack a).body = (stack b).body := by simp only [Stack.body,stack,sp]
  have same := h.stack_eq.trans (st.trans q.stack_eq.symm)
  obtain ⟨e,len,u,v⟩ := h.toListing.prefix q.toListing sp fit

  have eq := setup_public (initial a) (initial b)
    ((h.position fit more).trans (q.position fit more).symm) same
    (h.init_grants fit more) (q.init_grants fit more)
  refine ⟨_,?_,u.append (h.init_path fit more),v.append ?_⟩
  · rw [List.length_append,len,setup_length]
  · rw [eq];exact q.init_path fit more

#print axioms Launch.paired

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
