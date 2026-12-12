import Proofs.BlsFp2MulFpStandard.RISCVResources

namespace Crypto.BlsFp2MulFpStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_read64 restricted_exec restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

set_option maxRecDepth 10000

noncomputable def clipped {base : Addr} (c : Resources base) : Resources base := by
  let v := view (scope c.cpu) c.cpu
  refine {
    cpu := v, pc := c.pc, placed := ?_, codeExtent := c.codeExtent,
    alignedSP := c.alignedSP, stackNoWrap := c.stackNoWrap, linkAligned := c.linkAligned,
    alignedLeft := c.alignedLeft, alignedRight := c.alignedRight, alignedOut := c.alignedOut, alignedTable := c.alignedTable,
    leftReadable := ⟨c.leftReadable.extent, ?_⟩, rightReadable := ⟨c.rightReadable.extent, ?_⟩,
    tableReadable := ⟨c.tableReadable.extent, ?_⟩, stackReadable := ⟨c.stackReadable.extent, ?_⟩, outExtent := c.outExtent,
    writeStack := ?_, writeOut := ?_, outSepLeft := c.outSepLeft, outSepRight := c.outSepRight,
    outSepCode := c.outSepCode, outSepTable := c.outSepTable, stackSepLeft := c.stackSepLeft,
    stackSepRight := c.stackSepRight, stackSepCode := c.stackSepCode, stackSepTable := c.stackSepTable,
    stackSepOut := c.stackSepOut, poolMatches := ?_, leftCanonical := ?_, inverseMatches := ?_, rightCanonical := ?_ }
  · refine ⟨?_, ?_, c.placed.even⟩
    · intro id j fit
      change UInt8.ofBitVec (v.mem.read8 (id.addr c.cpu + BitVec.ofNat 64 j)) = _
      rw [view_mem, restricted_read8]
      exact c.placed.image id j fit
    · intro id
      change v.mem.canExec (id.addr c.cpu) (byteLength id.bytes + 2) = true
      rw [view_mem, restricted_exec (scope := scope c.cpu) (m := c.cpu.mem) (fun j fit => (codeHeld c).held id j fit)]
      exact c.placed.exec id
  · intro p hit
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr (.inr (.inl hit))))) (c.leftReadable.read p hit)
  · intro p hit
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr (.inr (.inr hit))))) (c.rightReadable.read p hit)
  · intro p hit
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr (.inl hit)))) (c.tableReadable.read p hit)
  · intro p hit
    rw [view_mem]
    exact restrict_byte_read (.inr (.inl hit)) (c.stackReadable.read p hit)
  · intro p hit
    rw [view_mem]
    exact restrict_byte_write (.inl hit) (c.writeStack p hit)
  · intro p hit
    rw [view_mem]
    exact restrict_byte_write (.inr hit) (c.writeOut p hit)
  · change readLimbs (view (scope c.cpu) c.cpu).mem (constants c.cpu).base = _
    simpa only [view_mem, readLimbs, restricted_read64] using c.poolMatches
  · intro hi
    change (readLimbs (view (scope c.cpu) c.cpu).mem (lane (left c.cpu) hi).base).value < _
    simpa only [view_mem, readLimbs, restricted_read64] using c.leftCanonical hi
  · change (view (scope c.cpu) c.cpu).mem.read64 ((constants c.cpu).base + 48#64) = _
    simpa only [view_mem, restricted_read64] using c.inverseMatches
  · change (readLimbs (view (scope c.cpu) c.cpu).mem (right c.cpu).base).value < _
    simpa only [view_mem, readLimbs, restricted_read64] using c.rightCanonical

theorem clipped_permissions {base : Addr} (c : Resources base) :
    ScopedPermissions (scope c.cpu) (clipped c).cpu.mem := by
  change ScopedPermissions (scope c.cpu) (view (scope c.cpu) c.cpu).mem
  rw [view_mem]
  exact restricted_scope _ _

end Crypto.BlsFp2MulFpStandard.RISCV64
