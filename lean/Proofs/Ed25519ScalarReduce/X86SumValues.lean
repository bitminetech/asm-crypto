import Proofs.Ed25519ScalarReduce.X86UpperValue
import Proofs.Ed25519ScalarReduce.X86SumGeometry
import Proofs.Ed25519ScalarReduce.ARMSum

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Ed25519.ScalarReduce.ARM64 (order_words order_lt_radix words_decode montgomery_decode)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul (radix referenceValue)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.P256.ModMul.X86_64 (NativeResult readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)

structure SumWords (base : Val) (cpu : Cpu) (left right : Words) : Prop where
  leftStored : readLimbs (sumEntry base cpu).mem ((snapshotRegion cpu).base + 64#64) = left
  rightStored : readLimbs (sumEntry base cpu).mem ((snapshotRegion cpu).base + 96#64) = right
  leftBound : left.value < order
  rightBound : right.value < order
  leftReference : left.value = referenceValue order (readLimbs cpu.mem (cpu.regs.get .rdi)).value (radix ^ 2 % order)
  rightReference : right.value =
    referenceValue order (readLimbs cpu.mem (cpu.regs.get .rdi + 32#64)).value (radix ^ 3 % order)

attribute [local irreducible] afterLower afterUpper beforeFirst beforeUpper beforeSum

theorem Invocation.sum_words {base : Val} (call : Invocation base) : ∃ left right, SumWords base call.cpu left right := by
  obtain ⟨_, left, lo⟩ := call.lower_run
  obtain ⟨upEvents, upPath, upArgs⟩ := call.upper_entry_path
  obtain ⟨_, right, hi⟩ := call.upper_run
  let lc := call.lower_input
  let uc := call.upper_child upArgs upPath
  have lCPU : lc.cpu = lowerEntry base call.cpu := lower_input_state call
  have uCPU : uc.cpu = upperEntry base call.cpu := upper_input_state call upArgs upPath
  have lowerNative : NativeResult (ScalarMul.X86_64.reordered lc.cpu) (afterLower base call.cpu) left := by
    rw [lCPU]
    exact lo.value
  have upperNative : NativeResult (ScalarMul.X86_64.reordered uc.cpu) (afterUpper base call.cpu) right := by
    rw [uCPU]
    exact hi.value
  let lowSlot := regionSlice (scratchRegion call.cpu) 120 32
  let highSlot := regionSlice (scratchRegion call.cpu) 152 32
  have ug := call.upper_geometry upArgs
  have sa := hi.sum_arguments
  have lv : lowSlot.Valid := regionSlice_valid _ 120 32 call.scratch.extent (by change 152 ≤ 240; decide)
  have hv : highSlot.Valid := regionSlice_valid _ 152 32 call.scratch.extent (by change 184 ≤ 240; decide)
  have lowerModulus : (readLimbs lc.cpu.mem (ScalarMul.X86_64.tableRegion lc.cpu).base).value = order := by
    rw [lCPU, call.lower_geometry.table]
    exact (congrArg Words.value call.lower_modulus_limbs).trans order_words
  have upperModulus : (readLimbs uc.cpu.mem (ScalarMul.X86_64.tableRegion uc.cpu).base).value = order := by
    rw [uCPU, ug.table]
    exact (congrArg Words.value (call.modulus_limbs_after upPath)).trans order_words
  have lowBound := product_bounded lc lowerNative lowerModulus
  have highBound := product_bounded uc upperNative upperModulus
  have lowStored : readLimbs (afterLower base call.cpu).mem lowSlot.base = left := by
    have result := product_stored lc lowerNative
    rwa [lCPU, call.lower_geometry.result] at result
  have highStored : readLimbs (afterUpper base call.cpu).mem highSlot.base = right := by
    have result := product_stored uc upperNative
    rwa [uCPU, ug.result] at result
  have lowKept (p : Val) (here : lowSlot.Contains p) :
      (sumEntry base call.cpu).mem.read p = (afterLower base call.cpu).mem.read p := by
    have afterSum := call.slot_keeps_call .sum _ sa.stack 120 (by decide) (by decide) p here
    rw [sa.memory] at afterSum
    have intactScratch : ¬ (ScalarMul.X86_64.scratchRegion uc.cpu).Contains p := by
      rw [uCPU, ug.scratch]
      exact fun hit => regionSlices_disjoint _ 0 48 120 32 call.scratch.extent (by decide)
        (by change 152 ≤ 240; decide) p ⟨hit, here⟩
    have intactResult : ¬ (ScalarMul.X86_64.resultRegion uc.cpu).Contains p := by
      rw [uCPU, ug.result]
      exact fun hit => regionSlices_disjoint _ 120 32 152 32 call.scratch.extent (by decide)
        (by change 184 ≤ 240; decide) p ⟨here, hit⟩
    have upperKeep := multiply_keeps uc upperNative p intactScratch intactResult
    rw [uCPU] at upperKeep
    have fromUpper := call.slot_keeps_call .upperProduct _ upArgs.stack 120 (by decide) (by decide) p here
    rw [upArgs.memory] at fromUpper
    exact afterSum.trans (upperKeep.trans fromUpper)
  have highKept (p : Val) (here : highSlot.Contains p) :
      (sumEntry base call.cpu).mem.read p = (afterUpper base call.cpu).mem.read p := by
    have path := call.slot_keeps_call .sum _ sa.stack 152 (by decide) (by decide) p here
    rwa [sa.memory] at path
  have lowValue := (read_limbs_of_agreement _ _ lowSlot lv (by change 32 ≤ 32; decide) lowKept).trans lowStored
  have highValue := (read_limbs_of_agreement _ _ highSlot hv (by change 32 ≤ 32; decide) highKept).trans highStored
  have lowPtr : lowSlot.base = (snapshotRegion call.cpu).base + 64#64 := by
    change call.cpu.regs.get .rsp - 240#64 + 120#64 = call.cpu.regs.get .rsp - 184#64 + 64#64
    bv_omega
  have highPtr : highSlot.base = (snapshotRegion call.cpu).base + 96#64 := by
    change call.cpu.regs.get .rsp - 240#64 + 152#64 = call.cpu.regs.get .rsp - 184#64 + 96#64
    bv_omega
  rw [lowPtr] at lowValue
  rw [highPtr] at highValue
  have lowReference := congrArg ofLE lo.encoding
  have radixFits : radix ^ 2 % order < radix := (Nat.mod_lt _ (by decide +kernel : 0 < order)).trans order_lt_radix
  rw [words_decode, montgomery_decode radixFits] at lowReference
  exact ⟨left, right, ⟨lowValue, highValue, lowBound, highBound, lowReference, hi.reference_value⟩⟩

end Crypto.Ed25519.ScalarReduce.X86_64
