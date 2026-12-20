import Proofs.BlsFastAggregateVerifyCached.ARMRoute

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


structure Listing (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : State) : Prop where
  entry : Entry l msg dst base a
  table : l.table.Encoding (l.table.keyAt (memory a)) (l.table.entryAt (memory a)) (memory a)

  output : a.mem.canWrite l.output 8 = true
  first : a.mem.canRead (l.table.list.base+8#64) 8 = true
  length : a.mem.canRead (l.table.list.base+16#64) 8 = true

variable (h : Listing l msg dst base a)
include h

theorem Listing.access : ChooseAccess (checked a) := by
  have e := h.entry.frame_checked.access
  have g := (h.entry.choose_effect).access
  change Retained a.mem (checked a).mem at e
  change Retained a.mem (cleared (checked a)) at g
  constructor
  · rw [h.entry.arg_output,retained_write_all e]
    exact h.output
  · rw [h.entry.arg_indices]
    exact g.reads _ _ h.first
  · rw [h.entry.arg_indices]
    exact g.reads _ _ h.length

theorem Listing.path (fit : l.fits) :
    LinkedExecution (imageAt base) (checked a) (chooseEvents (checked a)) (chosen (checked a)) :=
  Wrapper.choose_linked _ (h.entry.next_pc fit) h.entry.checked_live
    (h.entry.image _ (h.entry.frame_checked.effect l)) h.access

#print axioms Listing.access
#print axioms Listing.path

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
