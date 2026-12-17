import Proofs.KzgComputeCellsAndKzgProofs.RISCVResume
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.HMACSHA256 (stackRegion_valid stackRegion_slice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_outside enteredFrame_reg enteredFrame_pc enteredFrame_sp)
open Crypto.RISCV64 (reg_advance reg_put Reg)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append)

namespace Invocation
variable {base : Addr} {s : CPU} {n : Nat} (c : Invocation rom base s n)
include c

theorem local_valid : (localFrame s).Valid :=
  stackRegion_valid _ _ (Nat.le_trans (by decide : 112 ≤ 2704) c.enough)

theorem local_inside : ∀ p, (localFrame s).Contains p → (frame s).Contains p := by
  have q := stack_child (used := 0) (depth := 112) c.enough (by decide)
  simpa [localFrame,frame] using q

theorem header_valid : (buffers s n).header.Valid := by
  rw [Buffers.header_eq]
  exact regionSlice_valid _ _ _ c.mapping.scratch c.mapping.header

theorem outside {p : Addr} (away : ¬(frame s).Contains p) : (framed 0 s).mem.cells p = s.mem.cells p := by
  have h := caller_outside_delta _ c.local_valid p (fun hit => away (c.local_inside p hit))
  rw [(entered_frame_matches s).1]
  apply enteredFrame_outside
  simpa [localFrame,stackRegion,Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
    Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset] using Nat.le_trans (by decide : 104 ≤ 112) h

theorem size : ((framed 0 s).mem.read64 (s.reg 12#5)).toNat = n := by
  rw [← c.header]
  apply congrArg BitVec.toNat
  apply read64_eq_of_cells
  intro i
  exact c.outside (fun hit => c.mapping.stackStorage _ ⟨hit,
    c.mapping.header_inside _ (caller_region_contains_offset _ c.header_valid _ i.isLt)⟩)

theorem start :
    let u := runCode (enterCode ++ [capacityBranch]) s
    u.pc = base + (if n < required then 138#64 else 50#64) ∧
    u.reg 2#5 = localStack s ∧ u.mem = (framed 0 s).mem ∧
    u.reg 9#5 = s.reg 10#5 ∧ u.reg 18#5 = s.reg 11#5 ∧ u.reg 19#5 = s.reg 12#5 ∧
    u.reg 20#5 = s.reg 13#5 ∧ u.reg 21#5 = s.reg 14#5 ∧
    u.reg 3#5 = s.reg 3#5 ∧ u.reg 4#5 = s.reg 4#5 := by
  have arg (r : Reg) (hr : r ≠ 2#5) : (framed 0 s).reg r = s.reg r := by
    rw [(entered_frame_matches s).1]
    exact enteredFrame_reg _ _ _ hr
  dsimp only
  constructor
  · rw [checked_pc,arg _ (by decide),c.size,(entered_frame_matches s).1,enteredFrame_pc,c.pc,BitVec.add_assoc]
    unfold required
    split <;> rfl
  rw [run_append,enter_effect]
  simp only [runCode,List.foldl_cons,List.foldl_nil]
  rw [capacity_effect _ (by simp (config := {decide := true}) [saved,reg_advance,reg_put])]
  have sp : (framed 0 s).reg 2#5 = localStack s := by
    rw [(entered_frame_matches s).1,enteredFrame_sp];rfl
  simp (config := {decide := true}) [saved,reg_advance,reg_put,sp,arg]
  all_goals rfl

end Invocation

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
