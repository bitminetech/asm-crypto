import Proofs.BlsFpFromBytes64.RISCVOperandPath

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_core)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.X25519.Add.RISCV64 (scalar)

def zeroHead : List Op := zeroSetup.map .core
def zeroLoop : List Op := zeroBody.map .core

private theorem head_checked : checkFragment Image.wrapper.bytes 640 zeroHead = true := by decide +kernel
private theorem loop_checked : checkFragment Image.wrapper.bytes 646 zeroLoop = true := by decide +kernel

theorem zero_head_path {start curr : CPU} (placed : Placed start curr) (pc : curr.pc = start.pc + 640#64) :
    Path start curr (observations zeroHead curr) (zeroSeeded curr) := by
  have noOperands : sizedPhaseChecked 0 [] [] zeroHead = true := by decide +kernel
  have run := Path.one placed .wrapper head_checked pc (sized_phase_grants ⟨by simp, by simp⟩ noOperands)
  rw [zeroHead, run_core, zero_setup_effect] at run
  exact run

private theorem zero_loop_grants (curr : CPU)
    (ready : (Access.write (curr.reg 30#5) .double).permitted curr.mem = true) :
    DataGrants zeroLoop curr := by
  simp [zeroLoop, zeroBody, scalar, DataGrants, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, ready]

def zeroAfter (s : CPU) : Nat → CPU
  | 0 => zeroSeeded s
  | n + 1 => zeroStep (zeroAfter s n)

@[local simp] private theorem rebuilt (s : CPU) (pc : Addr) (m : Arm64.Memory) (r : Crypto.RISCV64.Reg) :
    (CPU.mk pc s.regs m).reg r = s.reg r := rfl

set_option maxRecDepth 16000 in
theorem zero_iteration (s : CPU) (i : Fin 4) :
    (zeroAfter s i).pc = s.pc + 6#64 ∧
      (zeroAfter s i).reg 30#5 = s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i.val) := by
  fin_cases i <;> simp (config := {decide := true}) [zeroAfter, zeroSeeded, zeroStep, Crypto.RISCV64.reg_put,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceSub]

theorem zero_iteration_path {base : Addr} (c : Invocation base) {s : CPU} (i : Fin 4)
    (sp : s.reg 2#5 = (localArea c.cpu).base) (pc : s.pc = c.cpu.pc + 640#64)
    {history : List (List Access)} (past : Path c.cpu c.cpu history (zeroAfter s i))
    (placed : Placed c.cpu (zeroAfter s i)) :
    Path c.cpu (zeroAfter s i) (observations zeroLoop (zeroAfter s i)) (zeroAfter s (i.val + 1)) := by
  have cursor := zero_iteration s i
  have entry : (zeroAfter s i).pc = c.cpu.pc + 646#64 := by
    rw [cursor.1, pc, BitVec.add_assoc]
    rfl
  have grant : (Access.write ((zeroAfter s i).reg 30#5) .double).permitted (zeroAfter s i).mem = true := by
    rw [cursor.2, sp, local_area_base]
    change (Access.write (c.cpu.reg 2#5 - 256#64 + BitVec.ofNat 64 (64 + 8 * i.val)) .double).permitted _ = true
    rw [local_stack_address, BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 by rfl,
      ← BitVec.ofNat_add]
    exact past.keeps_grant _ (double_write_window c.stackValid (original_stack_base_aligned c) c.writeStack
      (80 + (64 + 8 * i.val)) (by omega) (by change _ ≤ 336; have := i.isLt; omega))
  have run := Path.one placed .wrapper loop_checked entry (zero_loop_grants (zeroAfter s i) grant)
  rw [zeroLoop, run_core, zero_body_effect] at run
  exact run

end Crypto.BlsFpFromBytes64.RISCV64
