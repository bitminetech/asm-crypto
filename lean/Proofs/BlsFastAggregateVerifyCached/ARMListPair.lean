import Proofs.BlsFastAggregateVerifyCached.ARMListing
import Proofs.BlsFastAggregateVerifyCached.ARMClose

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

variable {fast : Bool}

variable (h : Listing l msg dst base a)
  (k₂ : Listing l msg dst base b)
  (sp : a.sp = b.sp)

include h k₂ sp in
theorem Listing.prefix (fit : l.fits) :
    ∃ e : List InstructionObservation, e.length = 23 ∧
      LinkedExecution (imageAt base) a e (chosen (checked a)) ∧ LinkedExecution (imageAt base) b e (chosen (checked b)) := by
  obtain ⟨e,len,ra,rb⟩ := h.entry.begin_pair k₂.entry sp
  have stack_eq : (stack a).body = (stack b).body := by
    simp only [Stack.body,stack,sp]
  have eq : chooseEvents (checked a) =
      chooseEvents (checked b) := by

    rw [chooseEvents,chooseEvents,h.entry.next_pc fit,k₂.entry.next_pc fit,h.entry.checked_stack,
      k₂.entry.checked_stack,stack_eq,h.entry.choice_pc h.table fit,k₂.entry.choice_pc k₂.table fit,
      h.entry.arg_indices,k₂.entry.arg_indices,h.entry.arg_output,k₂.entry.arg_output]
  refine ⟨_,?_,ra.append (h.path fit),rb.append ?_⟩
  · rw [List.length_append,len]
    rfl
  · rw [eq]
    exact k₂.path fit

include h k₂ sp in
theorem Listing.empty (fit : l.fits) (empty : l.table.indices = [])
    (link : a.readReg64 .lr = b.readReg64 .lr) :
    ∃ e u v, List.length e ≤ 33 ∧
      LinkedExecution (imageAt base) a e u ∧ LinkedExecution (imageAt base) b e v ∧
      Outcome l fast a u ∧ Outcome l fast b v := by
  obtain ⟨e,n,ra,rb⟩ := h.prefix k₂ sp fit
  obtain ⟨w,d,sa,sb,x,y⟩ := close_pair (fast := fast) h.entry k₂.entry
    (h.entry.empty_ready h.table fit empty)
    (k₂.entry.empty_ready k₂.table fit empty) link sp
  refine ⟨_,_,_,?_,ra.append sa,rb.append sb,x,y⟩
  rw [List.length_append,n]
  omega

#print axioms Listing.prefix
#print axioms Listing.empty

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
