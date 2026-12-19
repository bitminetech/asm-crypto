import Proofs.Secp256k1Sign.RISCVInput
import Proofs.Secp256k1PointMul.RISCVRestore

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly execute_liftPoly)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_execution caller_return_stack
  caller_return_slot caller_return_pc caller_return_memory savedOffset frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

/-- The signer's 1008-byte locals force full-width instructions in the spill
    and reload sequences. The final compressed return still occupies two bytes. -/
private def slots (store : Bool) : List Crypto.RISCV64.Op :=
  frameSlots.map fun slot =>
    if store then .store .double slot.register 2 (savedOffset 1008 slot)
    else .load .double slot.register 2 (savedOffset 1008 slot)

private def allocate : List Crypto.RISCV64.Op := .addi 2 2 (-1120#64) :: slots true
private def release : List Crypto.RISCV64.Op := slots false ++ [.addi 2 2 1120]

private def encode (ops : List Crypto.RISCV64.Op) (width : Nat) : List Op :=
  ops.map (fun op => scalar op width)

def saveCode := encode allocate 4
def restoreCode := encode release 4 ++ [scalar .ret 2]

theorem save_bytes : span 0 14 = saveCode := by decide +kernel
theorem closing_bytes : span 893 15 = restoreCode := by decide +kernel

private def frameOp : Crypto.RISCV64.Op → Bool
  | .addi .. | .store .double .. | .load .double .. => true
  | _ => false

private theorem wide_step (op : Crypto.RISCV64.Op) (h : frameOp op = true) (s : CPU) (n : Nat) :
    (scalar op 4).step (s.advance n) = ((scalar op 2).step s).advance (n+2) := by
  have pc : s.pc + BitVec.ofNat 64 n + 4#64 = s.pc + 2#64 + BitVec.ofNat 64 (n+2) := by
    rw [BitVec.ofNat_add]; bv_omega
  cases op <;> simp only [frameOp, Bool.false_eq_true] at h
  all_goals
    simp [scalar, Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, CPU.write, pc]

private theorem wide_run (ops : List Crypto.RISCV64.Op) (h : ops.all frameOp = true) (s : CPU) (n : Nat) :
    execute (encode ops 4) (s.advance n) = (execute (encode ops 2) s).advance (n + 2 * ops.length) := by
  induction ops generalizing s n with
  | nil => simp [encode, execute]
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    change execute (encode tail 4) ((scalar op 4).step (s.advance n)) =
      (execute (encode tail 2) ((scalar op 2).step s)).advance _
    rw [wide_step op h.1, ih h.2, List.length_cons]
    congr 1
    omega

private theorem widths (ops : List Crypto.RISCV64.Op) (h : ops.all frameOp = true) (s : CPU) :
    execute (encode ops 4) s = (execute (encode ops 2) s).advance (2 * ops.length) := by
  simpa only [CPU.advance, BitVec.add_zero, Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl]
    using wide_run ops h s 0

theorem run_append (left right : List Op) (s : CPU) :
    execute (left ++ right) s = execute right (execute left s) := by
  simp only [execute, List.foldl_append]

private theorem return_ignores_pc (s : CPU) (n : Nat) :
    execute [scalar .ret 2] (s.advance n) = execute [scalar .ret 2] s := by rfl

attribute [local irreducible] execute

theorem save_effect (s : CPU) :
    let t := execute saveCode s
    t.regs = (s.put 2 (s.reg 2 - 1120#64)).regs ∧ t.pc = s.pc + 56#64 ∧
      t.mem = writeWords s.mem (s.reg 2 - 112#64) (fun i => s.reg (frameSlot i).register) 13 := by
  have shape : encode allocate 2 = liftPoly (callerEnter 1008) := by decide +kernel
  have native := caller_enter_execution s 1008
  dsimp only
  rw [saveCode, widths _ (by decide +kernel), shape, execute_liftPoly]
  refine ⟨native.1, ?_, native.2.2⟩
  change (Crypto.Poly1305.RISCV64.execute (callerEnter 1008) s).pc + 28#64 = _
  rw [native.2.1, BitVec.add_assoc]
  rfl

theorem restore_effect (s : CPU) :
    execute restoreCode s = Crypto.Poly1305.RISCV64.execute (callerLeave 1008) s := by
  have shape : encode release 2 ++ [scalar .ret 2] = liftPoly (callerLeave 1008) := by decide +kernel
  rw [restoreCode, run_append, widths _ (by decide +kernel), return_ignores_pc,
    ← run_append, shape, execute_liftPoly]

theorem restore_status (s : CPU) : (execute restoreCode s).reg 10 = s.reg 10 := by
  exact ECDH.RISCV64.keeps_register _ s 10 (by decide +kernel)

end Crypto.Secp256k1.Sign.RISCV64
