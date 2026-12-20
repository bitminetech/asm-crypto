import Proofs.BlsFastAggregateVerifyCached.X86Listing
import Proofs.BlsFastAggregateVerifyCached.X86Close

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

open Crypto.BlsXmd.X86_64 (record)

variable (h : Listing l msg dst base fast auth a)
  (k₂ : Listing l msg dst base fast right b)
  (sp : a.regs.get .rsp = b.regs.get .rsp)

include h k₂ sp in
theorem Listing.prefix (fit : l.fits) :
    ∃ e : List Event, e.length = 22 ∧
      LinkedReplay (profileWrapperFamily fast base) auth a e (chosen (checked a)) ∧ LinkedReplay (profileWrapperFamily fast base) right b e (chosen (checked b)) := by
  obtain ⟨e,len,ra,rb⟩ := h.entry.begin_pair k₂.entry sp
  have stack_eq : (stack a).body = (stack b).body := by
    simp only [Stack.body,stack,sp]
  have eq : record (checked a).rip choose (chooseRows (checked a)) =
      record (checked b).rip choose (chooseRows (checked b)) := by

    rw [chooseRows,chooseRows,h.entry.next_pc fit,k₂.entry.next_pc fit,h.entry.checked_stack,
      k₂.entry.checked_stack,stack_eq,h.entry.arg_indices,k₂.entry.arg_indices,
      h.entry.arg_output h.valid,k₂.entry.arg_output k₂.valid]
  refine ⟨_,?_,ra.append (h.path fit),rb.append ?_⟩
  · rw [List.length_append,len]
    rfl
  · rw [eq]
    exact k₂.path fit

include h k₂ sp in
theorem Listing.empty (fit : l.fits) (empty : l.table.indices = [])
    :
    ∃ e u v, List.length e ≤ 32 ∧
      LinkedReplay (profileWrapperFamily fast base) auth a e u ∧ LinkedReplay (profileWrapperFamily fast base) right b e v ∧
      Outcome l a u ∧ Outcome l b v := by
  obtain ⟨e,n,ra,rb⟩ := h.prefix k₂ sp fit
  obtain ⟨w,d,sa,sb,x,y⟩ := close_pair h.entry k₂.entry
    (h.entry.empty_ready h.valid h.table fit empty)
    (k₂.entry.empty_ready k₂.valid k₂.table fit empty) sp
  refine ⟨_,_,_,?_,ra.append sa,rb.append sb,x,y⟩
  rw [List.length_append,n]
  omega

#print axioms Listing.prefix
#print axioms Listing.empty

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
