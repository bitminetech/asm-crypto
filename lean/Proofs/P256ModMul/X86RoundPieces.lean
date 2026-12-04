import Proofs.P256ModMul.X86Mac
import Proofs.KzgFrMul.X86SignedLow
import Proofs.P256ModMul.Montgomery

namespace Crypto.P256.ModMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (move move_effect load_word_effect)
open Crypto.Kzg.FrMul (pack pack_drop_low wordRadix)
open Crypto.Kzg.FrMul.X86_64 (inputWord limbWords topPlusOne clear_effect imul_low)

theorem digit_effect (s : Cpu) (off : Word) (n : Nat) (live : s.ms = none) :
    let out := execute (digitPrefix off n) s
    out.regs = (s.regs.set .r13 0).set .r14 (inputWord s .rbx off) ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + (3#64 + BitVec.ofNat 64 n) := by
  simp (config := {decide := true}) [digitPrefix, execute, clear_effect, load_word_effect, inputWord,
    Regs.get_set_ne, live, BitVec.add_assoc]

def inverseWord (s : Cpu) : Word := inputWord s .rcx 32

def modulusWords (s : Cpu) : List Word :=
  [inputWord s .rcx 0, inputWord s .rcx 8, inputWord s .rcx 16, inputWord s .rcx 24]

def leftWords (s : Cpu) : List Word :=
  [inputWord s .rsi 0, inputWord s .rsi 8, inputWord s .rsi 16, inputWord s .rsi 24]

theorem factor_effect (s : Cpu) (live : s.ms = none) :
    let out := execute factor s
    out.regs = s.regs.set .r15 (s.regs.get .r8 * inverseWord s) ∧
      out.rip = s.rip + 8#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [factor, execute, List.foldl_cons, List.foldl_nil, move_effect, live]
  rw [step_imulr _ _ _ _ (by simpa only [Live] using live) (by decide) (by rfl)]
  simp (config := {decide := true}) only [inverseWord, inputWord, Cpu.getReg, Cpu.readOperand, Cpu.readMem,
    fromReg, Ea.addr, Ea.offset, Value.trunc_q, Value.writeView_q, imul_low, Regs.get_set_same,
    Regs.get_set_ne, if_false, BitVec.add_assoc, and_true, Regs.set_set_same,
    show 3#64 + 5#64 = 8#64 by decide]
  rfl

theorem factor_numeric (s : Cpu) (live : s.ms = none) :
    ((execute factor s).regs.get .r15).toNat = correctionWord (inverseWord s).toNat (pack (topPlusOne s)) := by
  have h := (factor_effect s live).1
  rw [h, Regs.get_set_same, BitVec.toNat_mul, correctionWord]
  change (s.regs.get .r8).toNat * (inverseWord s).toNat % wordRadix =
    (((s.regs.get .r8).toNat + wordRadix * pack [s.regs.get .r9, s.regs.get .r10,
      s.regs.get .r11, s.regs.get .r12, s.regs.get .r13]) % wordRadix * (inverseWord s).toNat) % wordRadix
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s.regs.get .r8).isLt]

def shiftClobbers : List GPR := [.r8, .r9, .r10, .r11, .r12]

theorem shift_effect (s : Cpu) (live : s.ms = none) :
    let out := execute shiftLimb s
    limbWords out = (topPlusOne s).tail ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + 15#64 ∧ ∀ r ∉ shiftClobbers, out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) only [shiftLimb, execute, List.foldl_cons, List.foldl_nil,
    move_effect, live, limbWords, topPlusOne, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.tail_cons, Regs.get_set_same, Regs.get_set_ne, reduceCtorEq, BitVec.add_assoc, shiftClobbers,
    List.mem_cons, List.not_mem_nil, or_false, not_or, true_and, and_true]
  refine ⟨rfl, ?_⟩
  rintro r ⟨r8, r9, r10, r11, r12⟩
  simp [Regs.get_set_ne, Ne.symm r8, Ne.symm r9, Ne.symm r10, Ne.symm r11, Ne.symm r12]

theorem shift_numeric (s : Cpu) (live : s.ms = none) :
    pack (limbWords (execute shiftLimb s)) = pack (topPlusOne s) / wordRadix := by
  rw [(shift_effect s live).1]
  change pack [s.regs.get .r9, s.regs.get .r10, s.regs.get .r11, s.regs.get .r12, s.regs.get .r13] =
    pack ((s.regs.get .r8) :: [s.regs.get .r9, s.regs.get .r10, s.regs.get .r11,
      s.regs.get .r12, s.regs.get .r13]) / wordRadix
  exact pack_drop_low [s.regs.get .r8, s.regs.get .r9, s.regs.get .r10,
    s.regs.get .r11, s.regs.get .r12, s.regs.get .r13]

end Crypto.P256.ModMul.X86_64
