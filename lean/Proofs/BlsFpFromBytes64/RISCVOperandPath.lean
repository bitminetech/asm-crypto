import Proofs.BlsFpFromBytes64.RISCVFramePath
import Proofs.AES128GHASH.RISCV64.DataGrants

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_core data_grants_append)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Add.RISCV64 (scalar)
open AES128GHASH.RV64 (GhashOp OperandGrants loadBE load_be_grants)

private theorem core_data {ops : List Op} {s : CPU} :
    OperandGrants (ops.map GhashOp.aes) s → DataGrants ops s := by
  induction ops generalizing s with
  | nil => exact id
  | cons op rest ih =>
    intro all
    exact ⟨all.1, ih all.2⟩

private theorem one_load_checked (i : Fin 8) :
    checkFragment Image.wrapper.bytes (32 + 76 * i.val) ((loadLimb i).map .core) = true := by
  fin_cases i <;> decide +kernel

private theorem single_store_grant {curr : CPU} (i : Fin 8)
    (ready : (Access.write (curr.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted curr.mem = true) :
    DataGrants [.core (storeLimb i)] curr := by
  simp [DataGrants, storeLimb, scalar, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, ready]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem one_operand_path {base : Addr} (c : Invocation base) {s : CPU}
    {past : List (List Access)} (prev : Path c.cpu c.cpu past s) (placed : Placed c.cpu s)
    (i : Fin 8) (pc : s.pc = c.cpu.pc + BitVec.ofNat 64 (32 + 76 * i.val))
    (src : s.reg 18 = (input c.cpu).base) (sp : s.reg 2#5 = (localArea c.cpu).base) :
    Path c.cpu s (observations ((loadLimb i).map .core) s) (stagedLimb s i) := by
  have readByte (j : Nat) (fits : j < 8) :
      (Access.read (s.reg 18 + BitVec.ofNat 64 (sourceOffset i) + BitVec.ofNat 64 j) .byte).permitted s.mem = true := by
    rw [src, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply prev.keeps_grant
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and]
    exact c.readInput _ (caller_region_contains_offset _ c.inputValid _ (by change sourceOffset i + j < 64; unfold sourceOffset; have := i.isLt; omega))
  have regs : AES128GHASH.RV64.LoadRegs 5 18 6 := by constructor <;> decide +kernel
  have read := load_be_grants s 5 18 6 (BitVec.ofNat 64 (sourceOffset i)) regs readByte
  have shape : (readLimb i).map Op.core = loadBE 5 18 6 (BitVec.ofNat 64 (sourceOffset i)) := by
    fin_cases i <;> decide +kernel
  have first : DataGrants ((readLimb i).map Op.core) s := by
    rw [shape]
    exact core_data read
  let mid := runDecoded ((readLimb i).map Op.core) s
  have uniform : mid = execute (readLimb i) s := run_core _ _
  have readOnly := read_limb_effect s i
  have same := read_limb_keeps s i 2#5 (by decide) (by decide)
  have stored : DataGrants [.core (storeLimb i)] mid := by
    apply single_store_grant
    rw [uniform, readOnly.memory, same, sp, local_area_base]
    change (Access.write (c.cpu.reg 2#5 - 256#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
    rw [local_stack_address]
    change (Access.write ((stack c.cpu).base + 80#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 by rfl, ← BitVec.ofNat_add]
    exact prev.keeps_grant _ (double_write_window c.stackValid (original_stack_base_aligned c) c.writeStack
      (80 + 8 * i.val) (by omega) (by change _ ≤ 336; have := i.isLt; omega))
  have grants : DataGrants ((loadLimb i).map Op.core) s := by
    rw [load_limb_shape, List.map_append, data_grants_append]
    exact ⟨first, stored⟩
  have exactRun := Path.one placed .wrapper (one_load_checked i) pc grants
  rw [run_core, limb_effect s i] at exactRun
  exact exactRun

end Crypto.BlsFpFromBytes64.RISCV64
