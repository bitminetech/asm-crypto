import Proofs.Poly1305.RISCV64BlocksGrants
import Proofs.SHA512Block.RISCV64WideFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Keccak256 (byteLength)

private theorem wideDataStep {s t : CPU} (same : FrameDataEqual s t) (op : Op) (frame : frameOp op = true) :
    ((wideFrameOp op).accesses s).drop 1 = (op.accesses t).drop 1 := by
  have reg (r : Crypto.RISCV64.Reg) : s.reg r = t.reg r := by simp [CPU.reg, same.1]
  cases op with
  | core chacha =>
    cases chacha with
    | core hmac =>
      cases hmac with
      | scalar instr =>
        obtain ⟨op, len⟩ := instr
        cases op <;> simp only [frameOp, Bool.false_eq_true] at frame
        all_goals simp only [wideFrameOp, Crypto.SHA512Block.RISCV64.scalar, Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
          Crypto.RISCV64.Op.accesses, List.drop_succ_cons, List.drop_zero, reg]
      | sub | lui | jal => cases frame
    | addImmediateWord => cases frame
  | mul | sltu => cases frame

theorem wideFrameEvents {s t : CPU} (same : FrameDataEqual s t) (code : List Op)
    (frame : code.all frameOp = true) : dataEvents (code.map wideFrameOp) s = dataEvents code t := by
  induction code generalizing s t with
  | nil => rfl
  | cons instruction tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at frame
    simp only [List.map_cons, dataEvents, wideDataStep same instruction frame.1,
      ih (same.step instruction frame.1) frame.2]

end Crypto.Ed25519.PublicKey.RISCV64
