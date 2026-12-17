import Proofs.KzgComputeCellsAndKzgProofs.ARMResume
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.HMACSHA256 (stackRegion_valid stackRegion_slice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Arm64 (Reg State)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canRead)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.ARM64.Imported (runDecoded)

namespace Invocation
variable {base : Word} {s : State} {n : Nat} (c : Invocation rom base s n)
include c

theorem local_valid : (localFrame s).Valid :=
  stackRegion_valid _ _ (Nat.le_trans (by decide : 96 ≤ 2560) c.enough)

theorem local_inside : ∀ p, (localFrame s).Contains p → (frame s).Contains p := by
  have q := stack_child (used := 0) (depth := 96) c.enough (by decide)
  simpa [localFrame,frame] using q

theorem header_valid : (buffers s n).header.Valid := by
  rw [Buffers.header_eq]
  exact regionSlice_valid _ _ _ c.mapping.scratch c.mapping.header

theorem outside {p : Word} (away : ¬(frame s).Contains p) : (frameMem s 96).cells p = s.mem.cells p := by
  have h := caller_outside_delta _ c.local_valid p (fun hit => away (c.local_inside p hit))
  exact writeWords_outside _ _ _ _ _ h

theorem size : ((frameMem s 96).read64 (s.readReg64 .x2)).toNat = n := by
  rw [← c.header]
  apply congrArg BitVec.toNat
  apply read64_eq_of_cells
  intro i
  exact c.outside (fun hit => c.mapping.stackStorage _ ⟨hit,
    c.mapping.header_inside _ (caller_region_contains_offset _ c.header_valid _ i.isLt)⟩)


theorem local_aligned : (localStack s).toNat % 16 = 0 := by
  have := c.enough
  have := c.stackAlign
  rw [localStack,BitVec.toNat_sub_of_le (by change 96 ≤ s.sp.toNat;omega)]
  change (s.sp.toNat - 96) % 16 = 0
  omega

theorem saves : SaveGrants s := by
  have entry : s.spAligned = true := by
    simp [Arm64.State.spAligned, Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.stackAlign]
  refine ⟨entry, Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.local_aligned, ?_⟩
  intro i
  exact caller_region_write _ _ c.local_valid (fun p hit => c.writable p (.inl (c.local_inside p hit)))
    (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

theorem read_size : (frameMem s 96).canRead (s.readReg64 .x2) 8 = true := by
  rw [frameMem,writeWords_canRead]
  have h := caller_region_read _ _ c.header_valid
    (fun p hit => c.readable p (.inr (.inr (.inl (c.mapping.header_inside p hit)))))
    0 8 (by exact Nat.le_refl 8)
  simpa [buffers,Buffers.header] using h

theorem start :
    let u := runDecoded (enterCode ++ [capacityBranch]) s
    u.pc = base + (if required ≤ n then 68#64 else 160#64) ∧
    u.sp = localStack s ∧ u.status = .Running ∧ u.mem = frameMem s 96 ∧
    u.readReg64 .x19 = s.readReg64 .x0 ∧ u.readReg64 .x20 = s.readReg64 .x1 ∧
    u.readReg64 .x21 = s.readReg64 .x2 ∧
    u.readReg64 .x22 = s.readReg64 .x3 ∧ u.readReg64 .x23 = s.readReg64 .x4 := by
  rw [enter_effect _ c.saves c.read_size,c.size,c.pc]
  exact ⟨rfl,rfl,c.live,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Invocation

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
