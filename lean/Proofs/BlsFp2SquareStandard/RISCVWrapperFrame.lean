import Proofs.BlsFp2SquareStandard.RISCVLayout
import Proofs.BlsFp2SquareStandard.RISCVSchedule

namespace Crypto.BlsFp2SquareStandard.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.BlsFp2SquareStandard.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append run_core observations observations_append linear_run_pc)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def allocate : List Op := ((callerEnter 192).map .core).take 1

def spill : List Op := ((callerEnter 192).map .core).drop 1 ++ capturePointers

def restore : List Op := ((callerLeave 192).map .core).take 13

def finish : List Op := ((callerLeave 192).map .core).drop 13

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem entry_checks :
    checkFragment riscvInstructions 0 allocate = true ∧
    checkFragment riscvInstructions 2 spill = true ∧
    sizedPhaseChecked 304 [] [] allocate = true ∧
    sizedPhaseChecked 304 [] [2] spill = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem restore_checks :
    checkFragment riscvInstructions 90 restore = true ∧
    checkFragment riscvInstructions 116 finish = true ∧
    sizedPhaseChecked 304 [2] [] restore = true ∧
    sizedPhaseChecked 304 [] [] finish = true := by decide +kernel

private theorem no_windows {size : Nat} {code : List Op} {s : CPU}
    (checked : sizedPhaseChecked size [] [] code = true) : Crypto.AES128CTR.RISCV64.DataGrants code s :=
  sized_phase_grants ⟨by simp, by simp⟩ checked

theorem allocated_registers (s : CPU) :
    (runDecoded allocate s).pc = s.pc + 2#64 ∧ (runDecoded allocate s).reg 2 = (layout s).scratch := by
  let allocated := (s.advance 2).put 2#5 (s.reg 2#5 + (-304#64))
  change allocated.pc = s.pc + 2#64 ∧ allocated.reg 2#5 = s.reg 2#5 - 304#64
  refine ⟨rfl, ?_⟩
  simp only [allocated, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    if_neg (by decide : (2#5 : Crypto.RISCV64.Reg) ≠ 0), if_true, BitVec.sub_eq_add_neg]

private theorem work_write {s curr : CPU} (p : Permissions s curr) (off : Nat)
    (aligned : off % 8 = 0) (fits : off+8 ≤ 304) :
    (Access.write ((layout s).scratch + BitVec.ofNat 64 off) .double).permitted curr.mem = true := by
  rw [wrapper_offset, BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 by rfl, ← BitVec.ofNat_add]
  exact p.stackWrite _ (by omega) (by change _ ≤ 384; omega)

private theorem work_read {s curr : CPU} (p : Permissions s curr) (off : Nat)
    (aligned : off % 8 = 0) (fits : off+8 ≤ 304) :
    (Access.read ((layout s).scratch + BitVec.ofNat 64 off) .double).permitted curr.mem = true := by
  rw [wrapper_offset, BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 by rfl, ← BitVec.ofNat_add]
  exact p.stackRead _ (by omega) (by change _ ≤ 384; omega)

set_option maxRecDepth 15000 in
theorem enter_wrapper (s : CPU) (placed : Placed s s) (allowed : Permissions s s) :
    Path s s (observations capture s) (runDecoded capture s) := by
  have pc : s.pc = Image.addr s .wrapper + BitVec.ofNat 64 0 := by simp [Image.addr]
  have head := Path.one placed .wrapper entry_checks.1 pc (no_windows entry_checks.2.2.1)
  let allocated := runDecoded allocate s
  have rights := head.keeps_permissions allowed
  have windows : SizedWindows 304 [] [2] allocated := by
    refine ⟨by simp, ?_⟩
    intro r member off aligned room
    have one : r = 2#5 := by simpa using member
    subst r
    have sp : allocated.reg 2#5 = (layout s).scratch := (allocated_registers s).2
    rw [sp]
    exact work_write rights _ aligned room
  have tail := Path.one (head.keeps_placed placed) .wrapper entry_checks.2.1
    (allocated_registers s).1 (sized_phase_grants windows entry_checks.2.2.2)
  have split : capture = allocate ++ spill := by decide +kernel
  rw [split, run_append, observations_append]
  exact head.append tail

set_option maxRecDepth 15000 in
theorem leave_wrapper {start curr : CPU} (p : Placed start curr) (allowed : Permissions start curr)
    (pc : curr.pc = start.pc + 90#64) (sp : curr.reg 2 = (layout start).scratch) :
    Path start curr (observations ((callerLeave 192).map .core) curr)
      (runDecoded ((callerLeave 192).map .core) curr) := by
  have windows : SizedWindows 304 [2] [] curr := by
    refine ⟨?_, by simp⟩
    intro r member off aligned room
    have one : r = 2#5 := by simpa using member
    subst r
    change (Access.read (curr.reg 2 + BitVec.ofNat 64 off) .double).permitted curr.mem = true
    rw [sp]
    exact work_read allowed _ aligned room
  have head := Path.one p .wrapper restore_checks.1 pc (sized_phase_grants windows restore_checks.2.2.1)
  have atRestore : (runDecoded restore curr).pc = start.pc + 116#64 := by
    rw [linear_run_pc restore _ (by decide +kernel), pc, BitVec.add_assoc]
    rfl
  have tail := Path.one (head.keeps_placed p) .wrapper restore_checks.2.1 atRestore
    (no_windows restore_checks.2.2.2)
  have split : (callerLeave 192).map Op.core = restore ++ finish := by decide +kernel
  rw [split, run_append, observations_append]
  exact head.append tail

end Crypto.BlsFp2SquareStandard.RISCV64
