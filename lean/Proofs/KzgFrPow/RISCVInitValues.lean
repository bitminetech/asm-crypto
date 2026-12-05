import Proofs.KzgFrPow.RISCVInitGrants
import Proofs.KzgFrInverse.RISCVInitValues

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.Kzg.FrInverse.RISCV64
open Crypto.Kzg.FrInverse (decodeValue encodeValue oneWords one_words_value encode_one encode_decodeValue)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs wordAt)
open Crypto.P256.ModAdd (Words)
open EthLib.Cryptography.Bls (Fr)

theorem Invocation.base_copied_memory {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (baseCopied (powerFrame c.cpu)).mem =
      writeWords (powerFrame c.cpu).mem (originalCopy c.cpu).base
        (fun i => (powerFrame c.cpu).mem.read64 ((sourceArea c.cpu).base + BitVec.ofNat 64 (8 * i))) 4 := by
  let s := powerFrame c.cpu
  have src : (sourceArea c.cpu).base = s.reg 11#5 := (power_frame_register c.cpu).2.1.symm
  have dst : (originalCopy c.cpu).base = s.reg 2#5 + 32#64 := congrArg Region.base (copy_range c)
  have apart : (sourceArea c.cpu).Disjoint (originalCopy c.cpu) := fun p h =>
    c.stackSource p ⟨c.copy_inside p h.2, h.1⟩
  have result := base_copy_memory s (show (Crypto.BlsG1Neg.copyRegion (s.reg 11#5) 4).Valid from src ▸ c.sourceExtent)
    (show (Crypto.BlsG1Neg.copyRegion (s.reg 2#5 + 32#64) 4).Valid from dst ▸ c.copy_valid)
    (show (Crypto.BlsG1Neg.copyRegion (s.reg 11#5) 4).Disjoint (Crypto.BlsG1Neg.copyRegion (s.reg 2#5 + 32#64) 4)
      from src ▸ dst ▸ apart)
  rw [← src, ← dst] at result
  exact result

theorem Invocation.ready_scan_memory {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (readyScan c.cpu).mem =
      writeWords (baseCopied (powerFrame c.cpu)).mem (originalAccumulator c.cpu).base
        (fun i => (baseCopied (powerFrame c.cpu)).mem.read64 ((linkedOne base).base + BitVec.ofNat 64 (8 * i))) 4 := by
  let s := powerFrame c.cpu
  have dst : (originalAccumulator c.cpu).base = s.reg 2#5 := congrArg Region.base (accumulator_range c)
  have apart : (linkedOne base).Disjoint (originalAccumulator c.cpu) := fun p h =>
    c.stackOne p ⟨c.acc_inside p h.2, h.1⟩
  have result := initialized_memory s (power_frame_pc c.pc) c.oneExtent (dst ▸ c.acc_valid) (dst ▸ apart)
  rw [← dst] at result
  exact result

attribute [local irreducible] readyScan baseCopied powerFrame

theorem Invocation.before_one_cell {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Addr) (outside : ¬(totalStack c.cpu).Contains p) :
    (baseCopied (powerFrame c.cpu)).mem.cells p = c.cpu.mem.cells p :=
  frame_after_copy (powerFrame c.cpu).mem (baseCopied (powerFrame c.cpu)).mem c.cpu.mem
    (originalCopy c.cpu) (sourceArea c.cpu).base c.base_copied_memory c.copy_valid rfl p
    (fun h => outside (c.copy_inside p h)) (c.entry_cell p outside)

theorem Invocation.scan_cell {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Addr) (outside : ¬(totalStack c.cpu).Contains p) :
    (readyScan c.cpu).mem.cells p = c.cpu.mem.cells p :=
  frame_after_copy (baseCopied (powerFrame c.cpu)).mem (readyScan c.cpu).mem c.cpu.mem
    (originalAccumulator c.cpu) (linkedOne base).base c.ready_scan_memory c.acc_valid rfl p
    (fun h => outside (c.acc_inside p h)) (c.before_one_cell p outside)

def originalFr (s : CPU) : Fr := decodeValue (readLimbs s.mem (sourceArea s).base).value

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem Invocation.setup_values {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (readLimbs (readyScan c.cpu).mem (accumulator (readyScan c.cpu))).value = encodeValue Fr.one ∧
      (readLimbs (readyScan c.cpu).mem (copyAddress (readyScan c.cpu))).value = encodeValue (originalFr c.cpu) := by
  let u := powerFrame c.cpu
  let t := readyScan c.cpu
  have sp : t.reg 2#5 = u.reg 2#5 := c.scan_registers.2.2.1
  have acc : accumulator t = (originalAccumulator c.cpu).base := sp.trans (congrArg Region.base (accumulator_range c)).symm
  have copy : copyAddress t = (originalCopy c.cpu).base :=
    (congrArg (· + 32#64) sp).trans (congrArg Region.base (copy_range c)).symm
  have one := block_read_same (linkedOne base) c.oneExtent (by change 32 ≤ 32; decide)
    (fun p h => c.before_one_cell p (fun onStack => c.stackOne p ⟨onStack, h⟩))
  have baseWords := block_read_same (sourceArea c.cpu) c.sourceExtent (by change 32 ≤ 32; decide)
    (fun p h => c.entry_cell p (fun onStack => c.stackSource p ⟨onStack, h⟩))
  have apart : (originalAccumulator c.cpu).Disjoint (originalCopy c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ c.stack_extent (by decide) (by change 144 ≤ 256; decide)
  have preserveCopy := block_read_same (originalCopy c.cpu) c.copy_valid (by change 32 ≤ 32; decide) (m := t.mem)
    (n := (baseCopied u).mem) (fun p h => by
      change (readyScan c.cpu).mem.cells p = (baseCopied u).mem.cells p
      have stored := congrArg (fun m : Arm64.Memory => m.cells p) c.ready_scan_memory
      exact stored.trans (write32_frame (baseCopied (powerFrame c.cpu)).mem (originalAccumulator c.cpu) (linkedOne base).base
        c.acc_valid rfl p (fun there => apart p ⟨there, h⟩)))
  have onePlaced := (write32_result (baseCopied u).mem (originalAccumulator c.cpu).base (linkedOne base).base oneWords).mpr
    (one.trans c.oneMatch)
  have basePlaced := (write32_result u.mem (originalCopy c.cpu).base (sourceArea c.cpu).base
    (readLimbs c.cpu.mem (sourceArea c.cpu).base)).mpr baseWords
  have accumulatorWord : readLimbs t.mem (originalAccumulator c.cpu).base = oneWords :=
    (congrArg (fun m : Arm64.Memory => readLimbs m (originalAccumulator c.cpu).base) c.ready_scan_memory).trans onePlaced
  have copyWord : readLimbs t.mem (originalCopy c.cpu).base = readLimbs c.cpu.mem (sourceArea c.cpu).base :=
    preserveCopy.trans ((congrArg (fun m : Arm64.Memory => readLimbs m (originalCopy c.cpu).base) c.base_copied_memory).trans basePlaced)
  change (readLimbs t.mem (accumulator t)).value = _ ∧ (readLimbs t.mem (copyAddress t)).value = _
  refine ⟨?_, ?_⟩
  · rw [acc, accumulatorWord, one_words_value, encode_one]
  · rw [copy, copyWord, originalFr, encode_decodeValue _ c.canonical]

end Crypto.Kzg.FrPow.RISCV64
