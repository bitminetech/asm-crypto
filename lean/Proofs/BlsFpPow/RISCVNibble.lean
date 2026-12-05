import Proofs.BlsFpPow.RISCVCode
import Proofs.BlsFpPow.DigitWord
import Proofs.X25519Add.RISCV64Program

namespace Crypto.BlsFpPow.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.X25519.Add.RISCV64 (scalar)

def examine : List Op :=
  [.core (scalar (.srli 5 19 4) 4), .core (scalar (.slli 5 5 3) 2),
   .core (scalar (.add 5 5 18) 2), .core (scalar (.load .double 5 5 0) 4),
   .core (scalar (.slli 6 19 2) 4), .shiftNibble, .core (scalar (.andi 21 5 15) 4)]

theorem examine_sites :
    ((riscvInstructions.drop 47).take 7).mapM decodeChunk = some examine ∧
    ((riscvInstructions.drop 100).take 7).mapM decodeChunk = some examine := by
  decide +kernel

def execute (ops : List Op) (s : CPU) : CPU := ops.foldl (fun cpu op => op.step cpu) s

def exponentAddress (s : CPU) (i : Nat) : Addr :=
  s.reg 18 + BitVec.ofNat 64 (8 * (i / 16))

private theorem exponent_offset : ∀ i : Fin 96,
    (BitVec.ofNat 64 i.val >>> 4) <<< 3 = BitVec.ofNat 64 (8 * (i.val / 16)) := by
  decide +kernel

private theorem shift_count : ∀ i : Fin 96,
    ((BitVec.ofNat 64 i.val <<< 2).setWidth 6).toNat = 4 * i.val % 64 := by
  decide +kernel

structure Inspected (s out : CPU) (digit : Nat) : Prop where
  value : out.reg 21 = BitVec.ofNat 64 digit
  pc : out.pc = s.pc + 24#64
  stack : out.reg 2 = s.reg 2
  memory : out.mem = s.mem
  index : out.reg 19 = s.reg 19
  address : out.reg 18 = s.reg 18
  result : out.reg 9 = s.reg 9

set_option maxRecDepth 11000 in
set_option maxHeartbeats 4000000 in
theorem examine_effect (s : CPU) (e : Nat) (i : Fin 96)
    (counter : s.reg 19 = BitVec.ofNat 64 i.val)
    (literal : s.mem.read64 (exponentAddress s i.val) = exponentWord e (i.val / 16)) :
    Inspected s (execute examine s) (digit e i.val) := by
  unfold exponentAddress at literal
  let bits := exponentWord e (i.val / 16) >>> (4 * i.val % 64)
  have low : bits &&& 15#64 = BitVec.ofNat 64 (digit e i.val) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((digit_bound e i.val).trans (by decide))]
    exact digit_from_word e i.val
  constructor <;>
    simp (config := {decide := true}) [execute, examine, Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, CPU.reg, CPU.put, CPU.advance]
  · have register : s.regs[19] = BitVec.ofNat 64 i.val := counter
    have rcx : s.regs[18] = s.reg 18 := rfl
    rw [register, rcx, exponent_offset i, BitVec.add_comm _ (s.reg 18), literal]
    have count : ∀ j : Fin 96, (((BitVec.ofNat 64 j.val).toNat <<< 2) % 64) =
        4 * j.val % 64 := by
      decide +kernel
    rw [count i]
    exact low
  · bv_omega

end Crypto.BlsFpPow.RISCV64
