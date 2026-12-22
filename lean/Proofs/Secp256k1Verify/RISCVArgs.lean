import Proofs.Secp256k1Verify.ScalarLayout
import Proofs.Secp256k1Verify.RISCVCalls

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

def args (op : Scalar) : List Op :=
  [scalar (.addi 10 2 (BitVec.ofNat 64 op.left.offset)) 2] ++
   (match op.right with
    | some b => [scalar (.addi 11 2 (BitVec.ofNat 64 b.offset)) 2]
    | none => [scalar (.auipc 11 0x1000) 4,scalar (.addi 11 11 (0x374#64)) 4]) ++
  [scalar (.add 12 0 25) 2,scalar (.addi 13 2 (BitVec.ofNat 64 op.dst.offset)) 2]

def argsWidth (op : Scalar) : Nat := if op.right.isSome then 8 else 14

def argsOffset (j : Fin 8) : Nat := site (scalarSite j) - argsWidth (scalarAt j)

def argsFirst (j : Fin 8) : Nat := 422 + 5 * j.val + if j.val > 1 then 1 else 0

theorem args_bytes : ∀ j : Fin 8,
    span (argsFirst j) (args (scalarAt j)).length = args (scalarAt j) ∧
    argsOffset j + argsWidth (scalarAt j) = site (scalarSite j) ∧
    ((scalarAt j).right = none → argsOffset j + 0x1376 = 0x1948) := by
  decide +kernel

structure ScalarPrepared (op : Scalar) (s t : CPU) : Prop where
  lhs : t.reg 10 = s.reg 2 + BitVec.ofNat 64 op.left.offset
  rhs : t.reg 11 = match op.right with
    | some b => s.reg 2 + BitVec.ofNat 64 b.offset
    | none => s.pc + 0x1376#64
  modulus : t.reg 12 = s.reg 25
  output : t.reg 13 = s.reg 2 + BitVec.ofNat 64 op.dst.offset
  pc : t.pc = s.pc + BitVec.ofNat 64 (argsWidth op)
  memory : t.mem = s.mem
  saved : ∀ r : Reg, (r < 10#5 ∨ 13#5 < r) → t.reg r = s.reg r

theorem args_effect (op : Scalar) (s : CPU) :
    ScalarPrepared op s (runOps (args op) s) := by
  rcases op with ⟨left,_ | b,dst⟩ <;> constructor
  all_goals try
    intro r hr
    have h0 : 10 ≠ r.toNat := by bv_omega
    have h1 : 11 ≠ r.toNat := by bv_omega
    have h2 : 12 ≠ r.toNat := by bv_omega
    have h3 : 13 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [args,argsWidth,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc, *]

end Crypto.Secp256k1.Verify.RISCV64
