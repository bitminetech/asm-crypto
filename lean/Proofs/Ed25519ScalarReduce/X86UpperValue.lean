import Proofs.Ed25519ScalarReduce.X86LowerValue
import Proofs.Ed25519ScalarReduce.X86ProductValue

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2850000

open X86 Crypto.Baseline
open Crypto.Ed25519.ScalarReduce.ARM64 (order_words radix_cubed_words)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul (radix referenceValue)
open Crypto.P256.ModMul.X86_64 (NativeResult readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)

private theorem Invocation.upper_snapshot {base : Val} (call : Invocation base) :
    readLimbs (lowerEntry base call.cpu).mem ((snapshotRegion call.cpu).base + 32#64) =
      readLimbs call.cpu.mem (call.cpu.regs.get .rdi + 32#64) := by
  let sourceMem := (lowerEntry base call.cpu).mem
  let localPtr := (snapshotRegion call.cpu).base + 32#64
  let inputPtr := call.cpu.regs.get .rdi + 32#64
  have lane (i : Fin 4) : sourceMem.readSize .q (localPtr + BitVec.ofNat 64 (8 * i.val)) =
      call.cpu.mem.readSize .q (inputPtr + BitVec.ofNat 64 (8 * i.val)) := by
    let j : Fin 8 := ⟨4 + i.val, by have := i.isLt; omega⟩
    have offset : BitVec.ofNat 64 (8 * j.val) = 32#64 + BitVec.ofNat 64 (8 * i.val) := by
      change BitVec.ofNat 64 (8 * (4 + i.val)) = _
      rw [Nat.mul_add, BitVec.ofNat_add]
    have copied := call.lower_snapshot_word j
    rw [offset, ← BitVec.add_assoc, ← BitVec.add_assoc] at copied
    exact copied
  have w0 := lane 0
  change sourceMem.readSize .q (localPtr + 0#64) = call.cpu.mem.readSize .q (inputPtr + 0#64) at w0
  rw [BitVec.add_zero, BitVec.add_zero] at w0
  have w1 : sourceMem.readSize .q (localPtr + 8#64) = call.cpu.mem.readSize .q (inputPtr + 8#64) := lane 1
  have w2 : sourceMem.readSize .q (localPtr + 16#64) = call.cpu.mem.readSize .q (inputPtr + 16#64) := lane 2
  have w3 : sourceMem.readSize .q (localPtr + 24#64) = call.cpu.mem.readSize .q (inputPtr + 24#64) := lane 3
  change readLimbs sourceMem localPtr = readLimbs call.cpu.mem inputPtr
  simp only [readLimbs, w0, w1, w2, w3]

attribute [local irreducible] afterLower afterUpper beforeUpper beforeFirst

theorem Invocation.upper_left_input {base : Val} (call : Invocation base) (args : UpperArguments base call.cpu) :
    readLimbs (upperEntry base call.cpu).mem (ScalarMul.X86_64.leftRegion (upperEntry base call.cpu)).base =
      readLimbs call.cpu.mem (call.cpu.regs.get .rdi + 32#64) := by
  obtain ⟨_, answer, lower⟩ := call.lower_run
  let l := call.lower_input
  let lane := regionSlice (scratchRegion call.cpu) 88 32
  have geom := call.lower_geometry
  have upperGeom := call.upper_geometry args
  have lCPU : l.cpu = lowerEntry base call.cpu := lower_input_state call
  have effect : NativeResult (ScalarMul.X86_64.reordered l.cpu) (afterLower base call.cpu) answer := by
    rw [lCPU]; exact lower.value
  have valid : lane.Valid := regionSlice_valid _ _ _ call.scratch.extent (by change 120 ≤ 240; decide)
  have unchanged (p : Val) (hit : lane.Contains p) :
      (upperEntry base call.cpu).mem.read p = (lowerEntry base call.cpu).mem.read p := by
    have kept := multiply_keeps l effect p
      (by
        rw [lCPU, geom.scratch]
        exact fun other => regionSlices_disjoint _ 0 48 88 32 call.scratch.extent
          (by decide) (by change 120 ≤ 240; decide) p ⟨other, hit⟩)
      (by
        rw [lCPU, geom.result]
        exact fun other => regionSlices_disjoint _ 88 32 120 32 call.scratch.extent
          (by decide) (by change 152 ≤ 240; decide) p ⟨hit, other⟩)
    rw [lCPU] at kept
    have callKeep := call.slot_keeps_call .upperProduct _ args.stack 88 (by decide) (by decide) p hit
    rw [args.memory] at callKeep
    exact callKeep.trans kept
  have agreement := read_limbs_of_agreement _ _ lane valid (by change 32 ≤ 32; decide) unchanged
  have ptr : lane.base = (snapshotRegion call.cpu).base + 32#64 := by
    change call.cpu.regs.get .rsp - 240#64 + 88#64 = call.cpu.regs.get .rsp - 184#64 + 32#64
    bv_omega
  rw [upperGeom.left, agreement, ptr]
  exact call.upper_snapshot

theorem UpperRun.reference_value {base : Val} {call : Invocation base} {events answer}
    (run : UpperRun call events answer) :
    answer.value = referenceValue order (readLimbs call.cpu.mem (call.cpu.regs.get .rdi + 32#64)).value
      (radix ^ 3 % order) := by
  obtain ⟨_, path, args⟩ := call.upper_entry_path
  let u := call.upper_child args path
  have uCPU : u.cpu = upperEntry base call.cpu := upper_input_state call args path
  have geom := call.upper_geometry args
  have actual : NativeResult (ScalarMul.X86_64.reordered u.cpu) (afterUpper base call.cpu) answer := by
    rw [uCPU]; exact run.value
  have modulus : (readLimbs u.cpu.mem (ScalarMul.X86_64.tableRegion u.cpu).base).value = order := by
    rw [uCPU, geom.table, call.modulus_limbs_after path, order_words]
  have right : (readLimbs u.cpu.mem (ScalarMul.X86_64.rightRegion u.cpu).base).value = radix ^ 3 % order := by
    rw [uCPU, geom.right]
    change (readLimbs (upperEntry base call.cpu).mem ((poolRegion base).base + 104#64)).value = _
    rw [call.pool_limbs_after path 13 (by decide), radix_cubed_words]
  have numeric := product_value u actual modulus
  change answer.value = referenceValue order
    (readLimbs u.cpu.mem (ScalarMul.X86_64.leftRegion u.cpu).base).value
    (readLimbs u.cpu.mem (ScalarMul.X86_64.rightRegion u.cpu).base).value at numeric
  rw [right, uCPU, call.upper_left_input args] at numeric
  exact numeric

end Crypto.Ed25519.ScalarReduce.X86_64
