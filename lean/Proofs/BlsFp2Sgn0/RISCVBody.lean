import Proofs.BlsFp2Sgn0.RISCVCode
import Proofs.BlsFp2Sgn0.Arithmetic
import Proofs.BlsFp2SignBit.RISCVSelect

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (Words)

def execute (code : List Op) (s : CPU) := code.foldl (fun a i => i.step a) s

structure FoldPreparation (s t : CPU) : Prop where
  count : t.reg 7#5 = 6#64
  accumulator : t.reg 5#5 = 0#64
  cursor : t.reg 29#5 = s.reg 2#5
  parity : t.reg 19#5 = parityBit (readLimbs s.mem (s.reg 2#5))
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  input : t.reg 18#5 = s.reg 18#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 12#64

set_option maxRecDepth 12000 in
theorem fold_preparation (s : CPU) : FoldPreparation s (execute beforeFold s) := by
  have zero := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [beforeFold, execute, scalar, Op.step,
    Crypto.X25519.Add.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.reg_put, BitVec.add_assoc, zero, readLimbs, parityBit]

theorem lift_execute (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    execute (ops.map Op.core) s = Crypto.Poly1305.RISCV64.execute ops s := by
  unfold execute Crypto.Poly1305.RISCV64.execute
  rw [List.foldl_map]
  rfl

def foldCode (count : Nat) : List Op := (List.replicate count foldStep).flatten

theorem lifted_loop (count : Nat) :
    foldCode count = (Crypto.BlsFp2SignBit.RISCV64.foldCode count).map Op.core := by
  induction count with
  | zero => rfl
  | succ n ih =>
    simp only [foldCode, Crypto.BlsFp2SignBit.RISCV64.foldCode, List.replicate_succ,
      List.flatten_cons, List.map_append] at ih ⊢
    exact congrArg (foldStep ++ ·) ih

theorem folded (s : CPU) (count : Nat) (fits : count < 2 ^ 64) (size : s.reg 7#5 = BitVec.ofNat 64 count) :
    Crypto.BlsFp2SignBit.RISCV64.Reduction s (execute (foldCode count) s) count := by
  rw [lifted_loop, lift_execute]
  exact Crypto.BlsFp2SignBit.RISCV64.fold_effect s count fits size

structure SecondArguments (s t : CPU) : Prop where
  flag : t.reg 20#5 = if s.reg 5#5 = 0#64 then 1#64 else 0#64
  low : t.reg 19#5 = s.reg 19#5
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  localOutput : t.reg 10#5 = s.reg 2#5
  input : t.reg 11#5 = s.reg 18#5 + 48#64
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 10#64

theorem second_arguments (s : CPU) : SecondArguments s (execute beforeSecond s) := by
  have zero := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [beforeSecond, execute, scalar, Op.step,
    Crypto.X25519.Add.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, BitVec.add_assoc, zero]

structure Emitted (s t : CPU) : Prop where
  result : t.mem = s.mem.write64 (s.reg 9#5) (s.reg 19#5 ||| (s.mem.read64 (s.reg 2#5) &&& s.reg 20#5))
  stack : t.reg 2#5 = s.reg 2#5
  pc : t.pc = s.pc + 14#64

theorem emit_effect (s : CPU) : Emitted s (execute emit s) := by
  constructor <;> simp (config := {decide := true}) [emit, execute, scalar, Op.step,
    Crypto.X25519.Add.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Width.store, Crypto.RISCV64.reg_put, BitVec.add_assoc, BitVec.or_comm]

end Crypto.BlsFp2Sgn0.RISCV64
