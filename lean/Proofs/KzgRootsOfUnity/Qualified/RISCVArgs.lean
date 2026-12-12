import Proofs.KzgRootsOfUnity.Qualified.RISCVPrelude
import Proofs.KzgFrPow.WordLayout

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64
open Crypto.Kzg.FrPow (limb limbAt ExponentWords)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

@[local simp] private theorem register_projection
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (r : Reg) :
    (CPU.mk pc s.regs mem).reg r = s.reg r := rfl

@[local simp] private theorem register_after_put
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (w r : Reg) (value : Addr) :
    (CPU.mk pc (s.put w value).regs mem).reg r = (s.put w value).reg r := rfl

def shiftedWords (s : CPU) : Words := ⟨s.reg 12, s.reg 13, s.reg 14, s.reg 15⟩

theorem store_exponent (s : CPU) :
    runCode exponentStores s = (s.write (writeLimbs s.mem (s.reg 2) (shiftedWords s))).advance 8 := by
  simp (config := {decide := true}) [exponentStores, runCode, Op.step, scalar, shiftedWords,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    writeLimbs, writeWords, wordAt, Width.store, CPU.advance, CPU.write, BitVec.add_assoc]

theorem exponent_limbs (s : CPU) (k : Nat) (positive : 1 ≤ k) (small : k ≤ 32)
    (count : s.reg 5 = BitVec.ofNat 64 k) (complement : s.reg 6 = BitVec.ofNat 64 (64 - k))
    (w0 : s.reg 12 = limb modulusMinusOne 0)
    (w1 : s.reg 13 = limb modulusMinusOne 1)
    (w2 : s.reg 14 = limb modulusMinusOne 2)
    (w3 : s.reg 15 = limb modulusMinusOne 3) (i : Nat) (fit : i < 4) :
    limbAt (shiftedWords (runCode exponentShift s)) i = (ExponentWords.ofNat (exponent (2 ^ k))).word i := by
  obtain ⟨first, second, third, last, _⟩ := exponent_shift_words s k positive small count complement
  change limbAt (shiftedWords (runCode exponentShift s)) i = limb (exponent (2 ^ k)) i
  rw [exponent_word i k positive small]
  interval_cases i
  · change (runCode exponentShift s).reg 12 = _
    rw [first, w0, w1]
  · change (runCode exponentShift s).reg 13 = _
    rw [second, w1, w2]
  · change (runCode exponentShift s).reg 14 = _
    rw [third, w2, w3]
  · change (runCode exponentShift s).reg 15 = _
    rw [last, w3, show 3 + 1 = (4 : Nat) from rfl, modulus_top_zero]
    simp [shiftWindow]

theorem stored_exponent_word (s : CPU) (i : Fin 4) :
    (runCode exponentStores s).mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
      limbAt (shiftedWords s) i.val := by
  rw [store_exponent, memory_advance, memory_write, writeLimbs]
  have word := Crypto.HMACSHA256.ARM64.writeWords_word s.mem (s.reg 2#5)
    (wordAt (shiftedWords s)) 4 i.val i.isLt (by decide)
  refine word.trans ?_
  obtain ⟨j, hj⟩ := i
  interval_cases j <;> rfl

private theorem call_state (s : CPU) (delta : Int) (site : Nat) :
    (nearCall delta site).step s =
      {s.put 1#5 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (delta - site)} := rfl

theorem generator_args (s : CPU) :
    runCode prepareGenerator s =
      ((((s.put 5#5 7#64).write (s.mem.write64 (s.reg 2#5 + 64#64) 7#64)).put
        10#5 (s.reg 2#5 + 64#64)).put 11#5 (s.reg 9#5)).advance 8 := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [prepareGenerator, move, runCode, Op.step, scalar, zero, Width.store, Arm64.Memory.writeSized,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  simp [CPU.advance, CPU.put, CPU.write, BitVec.add_assoc, zero]

theorem power_args (s : CPU) :
    runCode preparePower s =
      (((s.put 10#5 (s.reg 9#5)).put 11#5 (s.reg 2#5)).put 12#5
        (s.reg 2#5 + 32#64)).advance 6 := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [preparePower, move, runCode, Op.step, scalar, zero,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  simp [CPU.advance, CPU.put, CPU.write, BitVec.add_assoc, zero]

private theorem run_one (op : Op) (s : CPU) : runCode [op] s = op.step s := rfl

theorem near_call_pc (s : CPU) (delta : Int) (site : Nat) :
    ((nearCall delta site).step s).pc = s.pc + BitVec.ofInt 64 (delta - site) := rfl

theorem near_call_reg (s : CPU) (delta : Int) (site : Nat) (r : Reg) :
    ((nearCall delta site).step s).reg r = (s.put 1#5 (s.pc + 4#64)).reg r := rfl

theorem near_call_mem (s : CPU) (delta : Int) (site : Nat) :
    ((nearCall delta site).step s).mem = s.mem := rfl

def generatorCall := prepareGenerator ++ [nearCall riscvFromU64Delta riscvFromU64Call]

structure GeneratorArgs (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = fromU64Base base
  link : t.reg 1#5 = base + 0x8e#64
  stack : t.reg 2#5 = s.reg 2#5
  source : t.reg 10#5 = s.reg 2#5 + 64#64
  destination : t.reg 11#5 = s.reg 9#5
  memory : t.mem = s.mem.write64 (s.reg 2#5 + 64#64) 7#64

theorem call_generator_effect {base : Addr} {s : CPU} (site : s.pc = base + 0x82#64) :
    GeneratorArgs base s (runCode generatorCall s) := by
  rw [generatorCall, run_append, run_one]
  let pre := runCode prepareGenerator s
  have pp : pre.pc = s.pc + 8#64 := congrArg CPU.pc (generator_args s)
  have role (r : Reg) : pre.reg r = ((((s.put 5#5 7#64).write (s.mem.write64 (s.reg 2#5 + 64#64) 7#64)).put 10#5 (s.reg 2#5 + 64#64)).put 11#5 (s.reg 9#5)).reg r := congrArg (fun state => state.reg r) (generator_args s)
  change GeneratorArgs base s ((nearCall riscvFromU64Delta riscvFromU64Call).step pre)
  constructor
  · rw [near_call_pc, pp, site, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [near_call_reg, reg_put, if_pos rfl, pp, site, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [near_call_reg, reg_put, if_neg (by decide), role]
    simp [reg_put, reg_write]
  · rw [near_call_reg, reg_put, if_neg (by decide), role]
    simp [reg_put, reg_write]
  · rw [near_call_reg, reg_put, if_neg (by decide), role]
    simp [reg_put, reg_write]
  · rw [near_call_mem]
    exact congrArg CPU.mem (generator_args s)

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
