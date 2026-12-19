import Proofs.BlsMillerLoop.Rows
import Proofs.BlsMillerLoop.Pass
import Proofs.BlsMillerLoop.Copy

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsMiller (Copied)
open Crypto.BlsFp12Mul (values element)

structure Buffers where
  f : Word
  pairs : Word
  count : Nat
  work : Word

def Buffers.output (b : Buffers) := record b.f
def Buffers.entries (b : Buffers) := table b.pairs b.count
def Buffers.scratch (b : Buffers) : Region := ⟨b.work,1056⟩
def Buffers.row (b : Buffers) (i : Nat) := addr b.pairs i
def Buffers.temp (b : Buffers) := b.work + 288#64

structure Buffers.Valid (b : Buffers) : Prop where
  nonempty : 0 < b.count
  output : b.output.Valid
  entries : b.entries.Valid
  scratch : b.scratch.Valid
  outputEntries : b.output.Disjoint b.entries
  outputScratch : b.output.Disjoint b.scratch
  entriesScratch : b.entries.Disjoint b.scratch

structure Holds (b : Buffers) (m : Arm64.Memory) (s : State) : Prop where
  count : s.rows.length = b.count
  rows : Rows m b.pairs s.rows
  acc : Acc m b.f s.acc

structure AtEntry (b : Buffers) (m : Arm64.Memory) (xs : List Pair) : Prop where
  count : xs.length = b.count
  pairs : Pairs m b.pairs xs

variable {b : Buffers} {m n t : Arm64.Memory} {s : State} {xs : List Pair}

theorem Buffers.Valid.record_at (h : b.Valid) {i : Nat} (hi : i < b.count) :
    (record (b.row i)).Valid := row_valid h.entries hi

theorem Buffers.Valid.line (h : b.Valid) : (source b.work).Valid := by
  have v := slice_valid b.scratch 0 288 h.scratch (by change 0+288 ≤ 1056;decide) (by decide)
  simpa only [Buffers.scratch,slice,source,BitVec.add_zero] using v

theorem Buffers.Valid.temporary (h : b.Valid) : (record b.temp).Valid :=
  slice_valid b.scratch 288 576 h.scratch (by change 288+576 ≤ 1056;decide) (by decide)

theorem Buffers.Valid.line_temp (h : b.Valid) : (source b.work).Disjoint (record b.temp) := by
  have sep := slices_disjoint b.scratch 0 288 288 576 h.scratch (by decide)
    (by change 288+576 ≤ 1056;decide) (by decide) (by decide)
  simpa only [slice,Buffers.scratch,source,record,Buffers.temp,BitVec.add_zero] using sep

theorem Buffers.Valid.bound (v : b.Valid) : 576*b.count < 2^64 := by
  have fact : b.pairs.toNat + 576*b.count ≤ 2^64 := v.entries
  omega

theorem AtEntry.start (h : AtEntry b m xs)
    (seed : ∀ i, i < b.count → Seed m n (b.row i))
    (one : values n b.f = BlsFp12CyclotomicPow.oneValue) : Holds b n (start xs) :=
  ⟨(List.length_map init).trans h.count,
   h.pairs.seed (fun i hi => seed i (hi.trans_eq h.count)), Acc.one one⟩

theorem Holds.keep (h : Holds b m s) (v : b.Valid)
    (entries : Unchanged m n b.entries) (output : Unchanged m n b.output) : Holds b n s := by
  refine ⟨h.count,h.rows.keep ?_ ?_,h.acc.keep v.output output⟩
  · rw [h.count];exact v.entries
  · rw [h.count];exact entries

theorem Holds.after_square (h : Holds b m s) (v : b.Valid)
    (entries : Unchanged m n b.entries)
    (result : values t b.work = BlsFp12Square.reference (element m b.f))
    (copy : Copied t n b.work b.f 72) : Holds b n (square s) := by
  refine ⟨(congrArg List.length (square_rows s)).trans h.count,?_,?_⟩
  · rw [square_rows]
    apply h.rows.keep
    · rw [h.count];exact v.entries
    · rw [h.count];exact entries
  · rw [square_acc]
    exact h.acc.squared result copy

theorem Holds.result (h : Holds b m (evaluate xs)) :
    values m b.f = BlsFp12Mul.fromFp12 (reference xs) ∧ Pairs m b.pairs xs := by
  have rows := h.rows.inputs
  rw [preserved] at rows
  exact ⟨h.acc.trans (congrArg BlsFp12Mul.fromFp12 (ethlib xs)),rows⟩

#print axioms Buffers.Valid.record_at
#print axioms Buffers.Valid.line
#print axioms Buffers.Valid.temporary
#print axioms Buffers.Valid.line_temp
#print axioms Buffers.Valid.bound
#print axioms AtEntry.start
#print axioms Holds.keep
#print axioms Holds.after_square
#print axioms Holds.result

end Crypto.BlsMillerLoop
