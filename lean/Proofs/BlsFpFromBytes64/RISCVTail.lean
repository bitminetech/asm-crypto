import Proofs.BlsFpFromBytes64.RISCVRestore
import Proofs.BlsFpFromBytes64.RISCVBody

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (execute align_link)
open Crypto.AES128CTR.RISCV64 (Op observations runDecoded run_core run_keeps_register run_append observations_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def leaveCode : List Op := leave.map .core
def reloadCode := leaveCode.take 13
def finishCode := leaveCode.drop 13
private theorem reload_checked : checkFragment Image.wrapper.bytes 704 reloadCode = true := by decide +kernel
private theorem finish_checked : checkFragment Image.wrapper.bytes 730 finishCode = true := by decide +kernel
private theorem reload_windows : sizedPhaseChecked 248 [2] [] reloadCode = true := by decide +kernel
private theorem finish_windows : sizedPhaseChecked 0 [] [] finishCode = true := by decide +kernel

def returned (s : CPU) : CPU := returnState (afterSum s)

structure ReturnResult {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  status : s.reg 10#5 = 0
  pc : s.pc = c.cpu.reg 1#5
  stack : s.reg 2#5 = c.cpu.reg 2#5
  frame : ∀ i : Fin 13, s.reg (slotReg i.val) = c.cpu.reg (slotReg i.val)
  memory : s.mem = (afterSum c.cpu).mem

theorem tail_grants {base : Addr} (c : Invocation base) {s : CPU} {events : List (List Access)}
    (run : Path c.cpu c.cpu events s) (body : BodyResult c s) : SizedWindows 248 [2] [] s := by
  refine ⟨?_, by simp⟩
  intro r member off aligned fit
  obtain rfl : r = 2#5 := by simpa using member
  have sp : s.reg 2#5 = c.cpu.reg 2#5 - 256#64 := body.stack.trans (local_area_base c.cpu)
  rw [sp, local_stack_address, BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 by rfl, ← BitVec.ofNat_add]
  exact run.keeps_grant _ (double_read_window c.stackValid (original_stack_base_aligned c) c.readStack
    (80 + off) (by omega) (by change _ ≤ 336; omega))

theorem saved_slot {base : Addr} (c : Invocation base) {s : CPU} (body : BodyResult c s) (i : Fin 13) :
    s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (144 + 8 * i.val)) = c.cpu.reg (slotReg i.val) := by
  have addr : s.reg 2#5 + BitVec.ofNat 64 (144 + 8 * i.val) =
      (savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have sp : s.reg 2#5 = (localArea c.cpu).base := body.stack
    rw [sp, local_area_base, saved_area_base]
    congr 1
    bv_omega
  rw [addr, ← captured_slot c.cpu i]
  apply read64_eq_of_cells
  intro j
  apply body.frame
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _
    (regionSlice_valid _ 224 104 c.stackValid (by change _ ≤ 336; decide)) _
    (by change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega)

attribute [local irreducible] afterSum returnState

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem tail_path {base : Addr} (c : Invocation base) {past : List (List Access)}
    (run : Path c.cpu c.cpu past (afterSum c.cpu)) (body : BodyResult c (afterSum c.cpu)) :
    Path c.cpu (afterSum c.cpu) (observations leaveCode (afterSum c.cpu)) (returned c.cpu) ∧
      ReturnResult c (returned c.cpu) := by
  let s := afterSum c.cpu
  have pc : s.pc = Image.wrapper.addr c.cpu + BitVec.ofNat 64 704 := by rw [Image.addr, Image.address, c.pc, body.pc]
  have placed := run.keeps_placed (original_placed c)
  have first := Path.one placed .wrapper reload_checked pc
    (sized_phase_grants (tail_grants c run body) reload_windows)
  have pc' : (runDecoded reloadCode s).pc = Image.wrapper.addr c.cpu + BitVec.ofNat 64 730 := by
    rw [linear_run_pc _ _ (by decide +kernel), pc, BitVec.add_assoc]
    rfl
  have suffix := Path.one (first.keeps_placed placed) .wrapper finish_checked pc'
    (sized_phase_grants ⟨by simp, by simp⟩ finish_windows)
  have path := first.append suffix
  have split : reloadCode ++ finishCode = leaveCode := List.take_append_drop 13 leaveCode
  rw [← observations_append, ← run_append, split, leaveCode, run_core, leave_effect] at path
  have status : (runDecoded leaveCode s).reg 10#5 = s.reg 10#5 := by
    apply run_keeps_register
    have safe : leaveCode.all (fun op => decide (op.registerTarget ≠ some 10#5)) = true := by decide +kernel
    exact fun op member => of_decide_eq_true (List.all_eq_true.mp safe op member)
  rw [leaveCode, run_core, leave_effect] at status
  refine ⟨path, ⟨status.trans body.status, ?_, ?_, ?_, return_mem s⟩⟩
  · have ra := saved_slot c body ⟨0, by decide⟩
    change s.mem.read64 (s.reg 2#5 + 144#64) = c.cpu.reg 1#5 at ra
    rw [returned, return_pc, ra]
    exact align_link _ c.returnAligned
  · have sp : s.reg 2#5 = (localArea c.cpu).base := body.stack
    rw [returned, return_sp, sp, local_area_base, BitVec.sub_add_cancel]
    rfl
  · intro i
    exact (return_slot s i).trans (saved_slot c body i)

end Crypto.BlsFpFromBytes64.RISCV64
