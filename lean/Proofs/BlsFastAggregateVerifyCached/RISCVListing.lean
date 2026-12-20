import Proofs.BlsFastAggregateVerifyCached.RISCVRoute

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


structure Listing (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : CPU) : Prop where
  entry : Entry l msg dst base a
  table : l.table.Encoding (l.table.keyAt (memory a)) (l.table.entryAt (memory a)) (memory a)

  output : (Access.write l.output .double).permitted a.mem = true
  first : (Access.read (l.table.list.base+8) .double).permitted a.mem = true
  length : (Access.read (l.table.list.base+16) .double).permitted a.mem = true

variable (h : Listing l msg dst base a)
include h

theorem Listing.access : Wrapper.ChooseAccess (checked a) := by
  have e := h.entry.frame_checked.access
  have out : (checked a).reg 16 = l.output := h.entry.arg_output
  have idx : (checked a).reg 11 = l.table.list.base := h.entry.arg_indices
  constructor
  · rw [out]
    exact retained_access e _ h.output
  · rw [idx]
    exact retained_access e _ h.first
  · rw [idx]
    exact retained_access e _ h.length

theorem Listing.path (fit : l.fits) :
    Replay base (checked a) (chooseLog (checked a)) (chosen (checked a)) :=
  Wrapper.choose_linked _ (h.entry.next_pc fit)
    (h.entry.image (checked a) (h.entry.frame_checked.effect l))
    (h.entry.code (checked a) (h.entry.frame_checked.effect l)) h.access.grants

#print axioms Listing.access
#print axioms Listing.path

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
