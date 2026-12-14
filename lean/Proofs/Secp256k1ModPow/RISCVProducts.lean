import Proofs.Secp256k1ModPow.RISCVControl
import Proofs.P256ModMul.RISCVReturn

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.AES128CTR.RISCV64 (aesCall)

inductive ProductSite where
  | square
  | multiply

def ProductSite.isSquare : ProductSite → Bool
  | .square => true
  | .multiply => false

def ProductSite.offset : ProductSite → Nat
  | .square => 86
  | .multiply => 138

def ProductSite.rightOffset : ProductSite → Addr
  | .square => 32#64
  | .multiply => 0#64

def ProductSite.displacement (site : ProductSite) : Addr :=
  BitVec.ofNat 64 (multiplierOffset - (site.offset + 8))

def ProductSite.instruction (site : ProductSite) : Op := .core (aesCall site.displacement)

@[simp] theorem square_instruction : ProductSite.square.instruction = square := rfl
@[simp] theorem multiply_instruction : ProductSite.multiply.instruction = multiply := rfl

def ProductSite.prepared (site : ProductSite) (s : CPU) : CPU := run (prepare site.isSquare) s

def ProductSite.callee (site : ProductSite) (s : CPU) : CPU := site.instruction.step (site.prepared s)

def ProductSite.dstOffset (site : ProductSite) : Addr := if site.isSquare then 64 else 32
def ProductSite.leftOffset (site : ProductSite) : Addr := if site.isSquare then 32 else 64

structure Prepared (site : ProductSite) (s t : CPU) : Prop where
  dst : t.reg 13 = s.reg 2 + site.dstOffset
  left : t.reg 10 = s.reg 2 + site.leftOffset
  right : t.reg 11 = s.reg 2 + site.rightOffset
  table : t.reg 12 = s.reg 19
  returnSlot : t.reg 1 = s.reg 1
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.pc + 8#64
  memory : t.mem = s.mem
  kept : ∀ r, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → t.reg r = s.reg r

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ProductSite.prepare_effect (site : ProductSite) (s : CPU) : Prepared site s (site.prepared s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [ProductSite.prepared, ProductSite.isSquare, ProductSite.leftOffset, ProductSite.dstOffset, ProductSite.rightOffset,
      run, prepare, move, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_zero, BitVec.add_assoc]
  all_goals
    intro r a b c d
    by_cases zero : r = 0#5
    · simpa only [zero, if_true] using (Crypto.RISCV64.reg_zero s).symm
    · simp only [zero, a, b, c, d, if_false]

private theorem call_state (site : ProductSite) (s : CPU) :
    site.callee s = { (site.prepared s).put 1 ((site.prepared s).pc + 4#64) with
      pc := (site.prepared s).pc + site.displacement } := rfl

set_option maxHeartbeats 2400000 in
theorem ProductSite.enters (site : ProductSite) (s : CPU) (base : Addr)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    (site.callee s).pc = base + BitVec.ofNat 64 multiplierOffset ∧
      (site.callee s).reg 1 = s.pc + 12#64 ∧ (site.callee s).reg 2 = s.reg 2 ∧
      (site.callee s).reg 13 = s.reg 2 + site.dstOffset ∧ (site.callee s).reg 10 = s.reg 2 + site.leftOffset ∧
      (site.callee s).reg 11 = s.reg 2 + site.rightOffset ∧ (site.callee s).reg 12 = s.reg 19 ∧
      (site.callee s).mem = s.mem := by
  have setup := site.prepare_effect s
  rw [call_state]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, setup.memory⟩
  · change (site.prepared s).pc + site.displacement = _
    rw [setup.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
    have delta : BitVec.ofNat 64 site.offset + (8#64 + site.displacement) = BitVec.ofNat 64 multiplierOffset := by
      cases site <;> decide +kernel
    rw [delta]
  · change ((site.prepared s).put 1 ((site.prepared s).pc + 4#64)).reg 1 = _
    simp (config := {decide := true}) [setup.pc, BitVec.add_assoc]
  all_goals
    first
    | change ((site.prepared s).put 1 ((site.prepared s).pc + 4#64)).reg 2 = _
    | change ((site.prepared s).put 1 ((site.prepared s).pc + 4#64)).reg 10 = _
    | change ((site.prepared s).put 1 ((site.prepared s).pc + 4#64)).reg 11 = _
    | change ((site.prepared s).put 1 ((site.prepared s).pc + 4#64)).reg 12 = _
    | change ((site.prepared s).put 1 ((site.prepared s).pc + 4#64)).reg 13 = _
    simp (config := {decide := true})
    first | exact setup.stack | exact setup.dst | exact setup.left | exact setup.right | exact setup.table

end Crypto.Secp256k1.ModPow.RISCV64
