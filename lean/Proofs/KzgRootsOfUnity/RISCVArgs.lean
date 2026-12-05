import Proofs.KzgRootsOfUnity.RISCVPrelude
import Proofs.KzgFrPow.WordLayout

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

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

private theorem generator_args (s : CPU) :
    runCode prepareGenerator s = ((s.put 10#5 (s.reg 2#5 + 32#64)).put 11#5 7#64).advance 4 := by
  simp (config := {decide := true}) [prepareGenerator, runCode, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  simp [CPU.advance, CPU.put, BitVec.add_assoc]

private theorem power_args (s : CPU) :
    runCode preparePower s =
      (((s.put 10#5 (s.reg 2#5 + 32#64)).put 11#5 (s.reg 2#5 + 32#64)).put 12#5
        (s.reg 2#5)).advance 6 := by
  simp (config := {decide := true}) [preparePower, move, runCode, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  simp [CPU.advance, CPU.put, BitVec.add_assoc]

private theorem run_one (op : Op) (s : CPU) : runCode [op] s = op.step s := rfl

structure GeneratorCallEffects (s out : CPU) (base : Addr) : Prop where
  pc : out.pc = fromU64Base base
  link : out.reg 1#5 = base + 0x88#64
  destination : out.reg 10#5 = s.reg 2#5 + 32#64
  input : out.reg 11#5 = 7#64
  stack : out.reg 2#5 = s.reg 2#5
  memory : out.mem = s.mem

structure PowerCallEffects (s out : CPU) (base : Addr) : Prop where
  pc : out.pc = powerBase base
  link : out.reg 1#5 = base + 0x92#64
  destination : out.reg 10#5 = s.reg 2#5 + 32#64
  input : out.reg 11#5 = s.reg 2#5 + 32#64
  exponent : out.reg 12#5 = s.reg 2#5
  stack : out.reg 2#5 = s.reg 2#5
  memory : out.mem = s.mem

private theorem generator_delta :
    (132#64 : Addr) + BitVec.ofInt 64 (riscvFromU64Delta - riscvFromU64Call) =
      BitVec.ofInt 64 riscvFromU64Delta := by decide +kernel

private theorem power_delta :
    (142#64 : Addr) + BitVec.ofInt 64 (riscvPowerDelta - riscvPowerCall) =
      BitVec.ofInt 64 riscvPowerDelta := by decide +kernel

theorem near_call_pc (s : CPU) (delta : Int) (site : Nat) :
    ((nearCall delta site).step s).pc = s.pc + BitVec.ofInt 64 (delta - site) := rfl

theorem near_call_reg (s : CPU) (delta : Int) (site : Nat) (r : Reg) :
    ((nearCall delta site).step s).reg r = (s.put 1#5 (s.pc + 4#64)).reg r := rfl

theorem near_call_mem (s : CPU) (delta : Int) (site : Nat) :
    ((nearCall delta site).step s).mem = s.mem := rfl

private theorem call_target {base pc target : Addr} {delta : Int} {site n : Nat}
    (position : pc = base + BitVec.ofNat 64 n)
    (relative : BitVec.ofNat 64 n + BitVec.ofInt 64 (delta - site) = target) :
    pc + BitVec.ofInt 64 (delta - site) = base + target := by
  rw [position, BitVec.add_assoc, relative]

private theorem call_link (s : CPU) (delta : Int) (site : Nat) :
    ((nearCall delta site).step s).reg 1#5 = s.pc + 4#64 := by
  rw [near_call_reg]
  simp

private theorem call_keeps (s : CPU) (delta : Int) (site : Nat) (r : Reg) (apart : r ≠ 1#5) :
    ((nearCall delta site).step s).reg r = s.reg r := by
  rw [near_call_reg, reg_put, if_neg apart]
  split
  · rename_i zero
    subst r
    exact (reg_zero s).symm
  · rfl

private theorem generator_call_summary {base : Addr} {s args : CPU}
    (position : args.pc = base + 132#64) (dest : args.reg 10#5 = s.reg 2#5 + 32#64)
    (input : args.reg 11#5 = 7#64) (stack : args.reg 2#5 = s.reg 2#5) (mem : args.mem = s.mem) :
    GeneratorCallEffects s ((nearCall riscvFromU64Delta riscvFromU64Call).step args) base := by
  refine ⟨?_, ?_, ?_, ?_, ?_, (near_call_mem _ _ _).trans mem⟩
  · exact (near_call_pc _ _ _).trans (call_target (n := 132) position generator_delta)
  · exact (call_link _ _ _).trans (by rw [position, BitVec.add_assoc]; rfl)
  · exact (call_keeps _ _ _ _ (by decide)).trans dest
  · exact (call_keeps _ _ _ _ (by decide)).trans input
  · exact (call_keeps _ _ _ _ (by decide)).trans stack

private theorem power_call_summary {base : Addr} {s args : CPU}
    (position : args.pc = base + 142#64) (dest : args.reg 10#5 = s.reg 2#5 + 32#64)
    (input : args.reg 11#5 = s.reg 2#5 + 32#64) (exp : args.reg 12#5 = s.reg 2#5)
    (stack : args.reg 2#5 = s.reg 2#5) (mem : args.mem = s.mem) :
    PowerCallEffects s ((nearCall riscvPowerDelta riscvPowerCall).step args) base := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (near_call_mem _ _ _).trans mem⟩
  · exact (near_call_pc _ _ _).trans (call_target (n := 142) position power_delta)
  · exact (call_link _ _ _).trans (by rw [position, BitVec.add_assoc]; rfl)
  · exact (call_keeps _ _ _ _ (by decide)).trans dest
  · exact (call_keeps _ _ _ _ (by decide)).trans input
  · exact (call_keeps _ _ _ _ (by decide)).trans exp
  · exact (call_keeps _ _ _ _ (by decide)).trans stack

theorem call_generator_effect {base : Addr} {s : CPU} (pc : s.pc = base + 0x80#64) :
    GeneratorCallEffects s (runCode (prepareGenerator ++ [nearCall riscvFromU64Delta riscvFromU64Call]) s) base := by
  rw [run_append, run_one]
  apply generator_call_summary
  all_goals simp (config := {decide := true}) [generator_args, pc, BitVec.add_assoc]

theorem call_power_effect {base : Addr} {s : CPU} (pc : s.pc = base + 0x88#64) :
    PowerCallEffects s (runCode (preparePower ++ [nearCall riscvPowerDelta riscvPowerCall]) s) base := by
  rw [run_append, run_one]
  apply power_call_summary
  all_goals simp (config := {decide := true}) [power_args, pc, BitVec.add_assoc]

end Crypto.Kzg.RootsOfUnity.RISCV64
