import Proofs.BlsFp12CyclotomicSquare.RISCVStages

namespace Crypto.BlsFp12CyclotomicSquare.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded run_append run_core observations observations_append linear_run_pc)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment fragment_replay)

private theorem wrapper_path {start s : CPU} {pos : Nat} {ops : List Op} (mapped : Placed start s)
    (bytes : checkFragment riscvInstructions pos ops = true)
    (pc : s.pc = start.pc + BitVec.ofNat 64 pos) (grants : DataGrants ops s) :
    Path start s (observations ops s) (runDecoded ops s) := by
  have replay := fragment_replay bytes pc (mapped.image .wrapper) (mapped.grants .wrapper) grants
  simpa only [List.append_nil] using Path.segment .wrapper replay (.nil _)

def allocate : List Op := enter.take 1

def spill : List Op := enter.drop 1 ++ [move 9 10, move 18 11]

def restore : List Op := leave.take 13

def finish : List Op := leave.drop 13

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem entry_checks :
    checkFragment riscvInstructions 0 allocate = true ∧
    checkFragment riscvInstructions 4 spill = true ∧
    sizedPhaseChecked 880 [] [] allocate = true ∧
    sizedPhaseChecked 880 [] [2] spill = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem restore_checks :
    checkFragment riscvInstructions 556 restore = true ∧
    checkFragment riscvInstructions 608 finish = true ∧
    sizedPhaseChecked 880 [2] [] restore = true ∧
    sizedPhaseChecked 880 [] [] finish = true := by decide +kernel

private theorem no_windows {size : Nat} {code : List Op} {s : CPU}
    (checked : sizedPhaseChecked size [] [] code = true) : Crypto.AES128CTR.RISCV64.DataGrants code s :=
  sized_phase_grants ⟨by simp, by simp⟩ checked

theorem allocated_registers (s : CPU) :
    (runDecoded allocate s).pc = s.pc + 4#64 ∧ (runDecoded allocate s).reg 2 = (layout s).work := by
  simp (config := {decide := true}) [allocate, enter, runDecoded, layout, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put,
    CPU.advance, BitVec.sub_eq_add_neg]

private theorem work_address (s : CPU) (off : Nat) :
    (layout s).work + BitVec.ofNat 64 off = (stack s).base + BitVec.ofNat 64 (384 + off) := by
  change s.reg 2#5 - 880#64 + BitVec.ofNat 64 off = s.reg 2#5 - 1264#64 + BitVec.ofNat 64 (384+off)
  rw [BitVec.ofNat_add]
  bv_omega

set_option maxRecDepth 15000 in
theorem enter_wrapper {base : Crypto.RISCV64.Addr} (c : Invocation base) :
    Path c.cpu c.cpu (observations capture c.cpu) (captured c.cpu) := by
  let s := c.cpu
  have pc : s.pc = s.pc + BitVec.ofNat 64 0 := by simp
  have head := wrapper_path c.placed entry_checks.1 pc (no_windows entry_checks.2.2.1)
  let allocated := runDecoded allocate s
  have windows : SizedWindows 880 [] [2] allocated := by
    refine ⟨by simp, ?_⟩
    intro r member off aligned room
    have one : r = 2#5 := by simpa using member
    subst r
    have sp : allocated.reg 2#5 = (layout s).work := (allocated_registers s).2
    rw [sp]
    rw [work_address]
    exact head.permission _ (c.writeStack _ (by omega) (by change _ ≤ 1264; omega))
  have tail := wrapper_path (head.keeps_placed c.placed) entry_checks.2.1
    (allocated_registers s).1 (sized_phase_grants windows entry_checks.2.2.2)
  change Path s s (observations capture s) (runDecoded capture s)
  have split : capture = allocate ++ spill := by decide +kernel
  rw [split, run_append, observations_append]
  exact head.append tail

set_option maxRecDepth 15000 in
theorem leave_wrapper {base : Crypto.RISCV64.Addr} (c : Invocation base) {curr : CPU}
    (p : Placed c.cpu curr) (allowed : Context c.cpu curr)
    (pc : curr.pc = c.cpu.pc + 556#64) (sp : curr.reg 2 = (layout c.cpu).work) :
    Path c.cpu curr (observations leave curr) (runDecoded leave curr) := by
  have windows : SizedWindows 880 [2] [] curr := by
    refine ⟨?_, by simp⟩
    intro r member off aligned room
    have one : r = 2#5 := by simpa using member
    subst r
    change (Access.read (curr.reg 2 + BitVec.ofNat 64 off) .double).permitted curr.mem = true
    rw [sp]
    rw [work_address]
    exact allowed.grants _ (c.readStack _ (by omega) (by change _ ≤ 1264; omega))
  have head := wrapper_path p restore_checks.1 pc (sized_phase_grants windows restore_checks.2.2.1)
  have atRestore : (runDecoded restore curr).pc = c.cpu.pc + 608#64 := by
    rw [linear_run_pc restore _ (by decide +kernel), pc, BitVec.add_assoc]
    rfl
  have tail := wrapper_path (head.keeps_placed p) restore_checks.2.1 atRestore
    (no_windows restore_checks.2.2.2)
  have split : leave = restore ++ finish := by decide +kernel
  rw [split, run_append, observations_append]
  exact head.append tail

end Crypto.BlsFp12CyclotomicSquare.RISCV64
