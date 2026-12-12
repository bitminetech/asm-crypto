import Proofs.KzgDomain.Qualified.ARMFinish
import Proofs.KzgDomain.Qualified.EthLib
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Crypto.Kzg.Domain.Qualified.ARM64

open Arm64 (Memory State)
open Crypto.KzgBitReversal (Index address entries)
open Crypto.P256.ModAdd (Words B)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

private def packed (w : Words) : BitVec 256 := w.high ++ w.midHigh ++ w.midLow ++ w.low

private theorem packed_value (w : Words) : (packed w).toNat = w.value := by
  simp only [packed, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt w.low.isLt, ← Nat.shiftLeft_add_eq_or_of_lt w.midLow.isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt w.midHigh.isLt]
  simp only [Words.value, Nat.shiftLeft_eq, B, Nat.reducePow]
  omega

private theorem read64_octet (m : Memory) (base : Word) (j : Nat) (inside : j < 8) :
    (m.read64 base).extractLsb' (8 * j) 8 = m.read8 (base + BitVec.ofNat 64 j) := by
  interval_cases j
  all_goals
    simp only [Memory.read64]
    repeat' first
      | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_eq_self

set_option maxRecDepth 4096 in
private theorem packed_octet (w : Words) (limb item : Nat) (wordFits : limb < 4) (byteFits : item < 8) :
    (packed w).extractLsb' (8 * (8 * limb + item)) 8 =
      (Crypto.P256.ModAdd.ARM64.wordAt w limb).extractLsb' (8 * item) 8 := by
  interval_cases limb
  all_goals
    simp (config := {decide := true}) only [packed, Crypto.P256.ModAdd.ARM64.wordAt]
    repeat' first
      | rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
      | rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    first
      | rfl
      | congr 1 <;> omega

private theorem limb_address (m : Memory) (base : Word) (j : Nat) (fits : j < 4) :
    Crypto.P256.ModAdd.ARM64.wordAt (readLimbs m base) j = m.read64 (base + BitVec.ofNat 64 (8 * j)) := by
  interval_cases j <;> simp [Crypto.P256.ModAdd.ARM64.wordAt, readLimbs]

theorem memory_byte (m : Memory) (base : Word) (j : Fin 32) :
    UInt8.ofBitVec (m.read8 (base + BitVec.ofNat 64 j.val)) = (toLE 32 (readLimbs m base).value)[j.val] := by
  have encoded : (toLE 32 (readLimbs m base).value)[j.val] =
      UInt8.ofBitVec ((packed (readLimbs m base)).extractLsb' (8 * j.val) 8) := by
    apply UInt8.toNat_inj.mp
    simp only [toLE, Vector.getElem_ofFn, UInt8.toNat_ofBitVec, ← packed_value]
    rfl
  rw [encoded]
  have limb : j.val / 8 < 4 := by have := j.isLt; omega
  have item : j.val % 8 < 8 := Nat.mod_lt _ (by decide)
  have index : 8 * (j.val / 8) + j.val % 8 = j.val := by omega
  have out := packed_octet (readLimbs m base) (j.val / 8) (j.val % 8) limb item
  rw [index, limb_address m base _ limb, read64_octet m _ _ item, BitVec.add_assoc, ← BitVec.ofNat_add, index] at out
  exact congrArg UInt8.ofBitVec out.symm

theorem read_entry (m : Memory) (base : Word) (i : Index 12) (j : Fin 32) :
    UInt8.ofBitVec (m.read8 (address base i j)) =
      (toLE 32 (readLimbs m (Crypto.Kzg.RootsOfUnity.element base i.val).base).value)[j.val] := by
  rw [address, Crypto.KzgBitReversal.offset, BitVec.ofNat_add, ← BitVec.add_assoc]
  rw [Nat.mul_comm i.val 32]
  change UInt8.ofBitVec (m.read8 ((base + BitVec.ofNat 64 (32 * i.val)) + BitVec.ofNat 64 j.val)) =
    (toLE 32 (readLimbs m (base + BitVec.ofNat 64 (32 * i.val))).value)[j.val]
  exact memory_byte m (base + BitVec.ofNat 64 (32 * i.val)) j

open Crypto.ARM64.Imported (InstructionObservation read8_of_cell projection_read64)
open Crypto.KzgBitReversal (reversed address_in_arena)
open Crypto.Kzg.RootsOfUnity (prefix_reference)

theorem permutation_pointwise {bits width : Nat} {p : Word} {before after : Word → BitVec 8}
    (result : Array.ofFn (entries (bits := bits) (stride := width) p after) =
      EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation
        (Array.ofFn (entries (bits := bits) (stride := width) p before)))
    (i : Index bits) (j : Fin width) :
    after (address p i j) = before (address p (reversed bits i) j) := by
  rw [← Crypto.KzgBitReversal.reference_eq_ethlib] at result
  have left : i.val < (Array.ofFn (entries (bits := bits) (stride := width) p after)).size :=
    by simpa only [Array.size_ofFn] using i.isLt
  have h := getElem_congr_coll (coll := Array (Fin width → BitVec 8)) (idx := Nat) (i := i.val) result (w := left)
  simp only [Crypto.KzgBitReversal.reference, Array.getElem_ofFn] at h
  exact congrFun h j

set_option maxHeartbeats 5000000 in
theorem permuted_value {base : Word} {s start mid actual reversedState : State}
    {c : Invocation base s} {env : Environment base s}
    {tick : Nat} {rootEvents wrapperEvents reverseEvents : List InstructionObservation}
    {wrapper : ReversalWrapper (mid := mid) c env (tick + rootEvents.length) wrapperEvents actual}
    {fpcr : BitVec 32}
    (roots : RootsRun (start := start) c env tick rootEvents mid)
    (reverse : ReversalRun wrapper fpcr reverseEvents reversedState)
    (i : Index 12) (j : Fin 32) :
    UInt8.ofBitVec (reversedState.mem.read8 (address (s.readReg64 .x0) i j)) =
      (reference[i.val]'(by rw [reference_size]; exact i.isLt))[j.val] := by
  let a := reverse.admission
  have arg : actual.readReg64 .x0 = s.readReg64 .x0 := by
    have proj : actual.readReg64 .x0 = (reversalEntry base mid).readReg64 .x0 := by
      simpa only [projection_read64] using (congrArg (·.readReg64 .x0) wrapper.cpu).symm
    exact proj.trans ((reversal_entry_registers roots.pc).2.2.1.trans
      ((roots.saved ⟨2, by decide⟩).trans (roots_entry_registers base s).2.2.2.2.1))
  have pointer := (congrArg (·.readReg64 .x0) a.cpu).trans arg
  have transport (bits width : Nat) (before after : State) (p : Word)
      (hbits : bits = 12) (hwidth : width = 32)
      (result : Array.ofFn (entries (bits := bits) (stride := width) p after.mem.read8) =
        EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation
          (Array.ofFn (entries (bits := bits) (stride := width) p before.mem.read8))) :
      Array.ofFn (entries (bits := 12) (stride := 32) p after.mem.read8) =
        EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation
          (Array.ofFn (entries (bits := 12) (stride := 32) p before.mem.read8)) := by
    subst bits width
    exact result
  have typed := transport a.call.bits a.call.stride a.call.cpu reversedState _
    a.bits a.stride reverse.result.result
  rw [pointer, a.cpu] at typed
  have word := permutation_pointwise typed i j
  have held : (scope base s).protected (address (s.readReg64 .x0) (reversed 12 i) j) :=
    .inr (.inr (address_in_arena (base := s.readReg64 .x0) (bits := 12) (stride := 32) c.tableValid _ _))
  rw [word, ← read8_of_cell _ (wrapper.cells _ held), read_entry, reference_at]
  exact congrArg (fun w : Vector UInt8 32 => w[j.val]) (prefix_reference roots.tablePrefix (reversed 12 i))

end Crypto.Kzg.Domain.Qualified.ARM64
