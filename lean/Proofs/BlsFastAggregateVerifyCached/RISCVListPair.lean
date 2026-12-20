import Proofs.BlsFastAggregateVerifyCached.RISCVListing
import Proofs.BlsFastAggregateVerifyCached.RISCVClose

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


variable (h : Listing l msg dst base a)
  (k₂ : Listing l msg dst base b)
  (sp : a.reg 2#5 = b.reg 2#5)

include h k₂ sp in
theorem Listing.prefix (fit : l.fits) :
    ∃ e : List (List Access), e.length = 29 ∧
      Replay base a e (chosen (checked a)) ∧ Replay base b e (chosen (checked b)) := by
  obtain ⟨e,len,ra,rb⟩ := h.entry.begin_pair k₂.entry sp
  have eq : chooseLog (checked a) =
      chooseLog (checked b) := by

    have z (a : CPU) (p : Entry l msg dst base a) :
        (checked a).reg 16 = l.output ∧ (checked a).reg 11 = l.table.list.base :=
      ⟨p.arg_output,p.arg_indices⟩
    rw [chooseLog,chooseLog,h.entry.next_pc fit,k₂.entry.next_pc fit,
      (z _ h.entry).1,(z _ h.entry).2,(z _ k₂.entry).1,(z _ k₂.entry).2]
  refine ⟨_,?_,ra.append (h.path fit),rb.append ?_⟩
  · rw [List.length_append,len]
    rfl
  · rw [eq]
    exact k₂.path fit

include h k₂ sp in
theorem Listing.empty (fit : l.fits) (empty : l.table.indices = [])
    :
    ∃ e u v, List.length e ≤ 46 ∧
      Replay base a e u ∧ Replay base b e v ∧
      Outcome l a u ∧ Outcome l b v := by
  obtain ⟨e,n,ra,rb⟩ := h.prefix k₂ sp fit
  obtain ⟨w,d,sa,sb,x,y⟩ := close_pair h.entry k₂.entry
    (h.entry.empty_ready h.table fit empty)
    (k₂.entry.empty_ready k₂.table fit empty) sp
  refine ⟨_,_,_,?_,ra.append sa,rb.append sb,x,y⟩
  rw [List.length_append,n]
  omega

#print axioms Listing.prefix
#print axioms Listing.empty

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
