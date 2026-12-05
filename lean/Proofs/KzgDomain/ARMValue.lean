import Proofs.KzgDomain.ARMSecond
import Proofs.KzgDomain.Reference
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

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

theorem permuted_value {base : Word} {s entry middle entered out : State} {c : Invocation base s}
    {env : Crypto.ARM64.Imported.BorrowEnvironment (scope base s) (fun _ => True)}
    {before roots callObs reverseObs : List Crypto.ARM64.Imported.InstructionObservation}
    (first : FirstCall c env before roots entry middle)
    (second : SecondCall c first.before_reversal env (before ++ roots).length callObs reverseObs entered out)
    (i : Index 12) (j : Fin 32) :
    UInt8.ofBitVec (out.mem.read8 (address (s.readReg64 .x0) i j)) =
      (reference[i.val]'(by rw [reference_size]; exact i.isLt))[j.val] := by
  let call := c.native_reversal first.before_reversal
  have output : call.cpu.readReg64 .x0 = s.readReg64 .x0 :=
    (reversal_entry_args base middle).2.2.1.trans first.before_reversal.destination
  have actual := congrFun (congrFun second.result.result i) j
  change out.mem.read8 (address (call.cpu.readReg64 .x0) i j) =
    call.cpu.mem.read8 (address (call.cpu.readReg64 .x0) (Crypto.KzgBitReversal.reversed 12 i) j) at actual
  rw [output] at actual
  rw [actual, reference_at]
  change UInt8.ofBitVec ((borrowedMemory (reversalScope base s) (reversalEntry base middle).mem).read8
    (address (s.readReg64 .x0) (Crypto.KzgBitReversal.reversed 12 i) j)) = _
  rw [borrowed_read8, (reversal_entry_args base middle).2.2.2.2.2.2.2, read_entry]
  have normal := first.root.result.value (Crypto.KzgBitReversal.reversed 12 i)
  have source : (viewedRoots base s).readReg64 .x0 = s.readReg64 .x0 := (roots_entry_registers base s).2.2.1
  rw [source] at normal
  exact congrArg (fun word : Vector UInt8 32 => word[j.val]) normal

end Crypto.Kzg.Domain.ARM64
