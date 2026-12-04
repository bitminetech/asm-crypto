import Proofs.X25519Invert.RISCV64Loop
import Proofs.X25519Invert.ARM64EntryValue

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.X25519.Add.ARM64 (storeWords readWords)
open Crypto.X25519.Mul.RISCV64 (SerialResult inputA inputB answer nthWord stackImage stackBase serial_effect)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

def savedInput (s : CPU) := memoryWords s (s.reg 2#5)
def accumulator (s : CPU) := memoryWords s (s.reg 2#5 + 32#64)

def CallSite.factor : CallSite → CPU → Words
  | .square => accumulator
  | .multiply => savedInput

private theorem CallSite.layout (site : CallSite) (s : CPU) :
    let called := site.callee s
    called.mem = s.mem ∧ called.reg 2#5 = s.reg 2#5 ∧ called.reg 10#5 = s.reg 2#5 + 32#64 ∧
      called.reg 11#5 = s.reg 2#5 + 32#64 ∧ called.reg 12#5 = s.reg 2#5 + site.rightOffset := by
  obtain ⟨_, first, second, third, mem, stable⟩ := site.prepare_effect s
  refine ⟨?_, (site.enter_keeps _ _ (by decide)).trans (stable _ (by decide) (by decide) (by decide)),
    (site.enter_keeps _ _ (by decide)).trans first, (site.enter_keeps _ _ (by decide)).trans second,
    (site.enter_keeps _ _ (by decide)).trans third⟩
  change (site.enter (site.prepare s)).mem = _
  rw [site.effect]
  exact mem

theorem CallSite.product_value (site : CallSite) (s : CPU) (serial : SerialResult (site.callee s) (site.product s)) :
    RepresentsProduct (accumulator s).bytes (site.factor s).bytes (accumulator (site.product s)).bytes := by
  obtain ⟨mem, stack, output, left, right⟩ := site.layout s
  have value := Crypto.X25519.Mul.RISCV64.answer_reference (site.callee s)
  have acc : accumulator (site.product s) = answer (site.callee s) := by
    unfold accumulator memoryWords
    rw [serial.stack, stack, serial.memory, output]
    have stored : writeWords (stackImage (site.callee s)) (s.reg 2#5 + 32#64) (nthWord (answer (site.callee s))) 4 =
        storeWords (stackImage (site.callee s)) (s.reg 2#5 + 32#64) (answer (site.callee s)) := by
      simp [nthWord, storeWords, writeWords]
    rw [stored]
    exact ARM64.read_store _ _ _
  rw [acc]
  change RepresentsProduct (memoryWords (site.callee s) ((site.callee s).reg 11#5)).bytes
    (memoryWords (site.callee s) ((site.callee s).reg 12#5)).bytes (answer (site.callee s)).bytes at value
  rw [left, right] at value
  simp only [memoryWords, mem] at value
  cases site
  · exact value
  · simpa only [CallSite.rightOffset, BitVec.add_zero] using value

theorem CallSite.product_saves_input (site : CallSite) (s : CPU) (serial : SerialResult (site.callee s) (site.product s)) :
    savedInput (site.product s) = savedInput s := by
  obtain ⟨mem, stack, output, _, _⟩ := site.layout s
  have same (n : Nat) (hn : n < 32) :
      (site.product s).mem.cells (s.reg 2#5 + BitVec.ofNat 64 n) = s.mem.cells (s.reg 2#5 + BitVec.ofNat 64 n) := by
    have offset : 32 ≤ ((s.reg 2#5 + BitVec.ofNat 64 n) - (s.reg 2#5 + 32#64)).toNat := by
      rw [ARM64.translated_difference, BitVec.toNat_sub, BitVec.toNat_ofNat n 64, Nat.mod_eq_of_lt (by omega : n < 2^64)]
      change 32 ≤ (2^64 - 32 + n) % 2^64
      rw [Nat.mod_eq_of_lt (by omega : 2^64 - 32 + n < 2^64)]
      omega
    have outside : 64 ≤ ((s.reg 2#5 + BitVec.ofNat 64 n) - stackBase (site.callee s)).toNat := by
      change 64 ≤ ((s.reg 2#5 + BitVec.ofNat 64 n) - ((site.callee s).reg 2#5 - 64#64)).toNat
      rw [stack, BitVec.sub_eq_add_neg (s.reg 2#5), ARM64.translated_difference]
      change 64 ≤ (BitVec.ofNat 64 n - (-64#64)).toNat
      rw [BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.toNat_add, BitVec.toNat_ofNat n 64,
        Nat.mod_eq_of_lt (by omega : n < 2^64)]
      change 64 ≤ (n + 64) % 2^64
      rw [Nat.mod_eq_of_lt (by omega : n + 64 < 2^64)]
      omega
    rw [serial.memory, output, writeWords_outside _ _ _ _ _ offset, stackImage,
      writeWords_outside _ _ _ _ _ outside, mem]
  unfold savedInput memoryWords
  rw [serial.stack, stack]
  exact ARM64.readWords_of_cells same

private theorem accum_of_state {s out : CPU} (sp : out.reg 2#5 = s.reg 2#5) (mem : out.mem = s.mem) :
    accumulator out = accumulator s := by simp only [accumulator, memoryWords, sp, mem]

private theorem input_of_state {s out : CPU} (sp : out.reg 2#5 = s.reg 2#5) (mem : out.mem = s.mem) :
    savedInput out = savedInput s := by simp only [savedInput, memoryWords, sp, mem]

theorem round_chain {base : Addr} {s : CPU} {i : Fin 255} (checked : RoundExit base s i)
    (counter : s.reg 18#5 = BitVec.ofNat 64 i.val) {original : Words} {rounds : Nat}
    (input : savedInput s = original)
    (chain : ProductChain original.bytes rounds (exponent / 2 ^ (i.val + 1)) (accumulator s).bytes) :
    savedInput (runRound s i) = original ∧
      ProductChain original.bytes (rounds + 1) (exponent / 2 ^ i.val) (accumulator (runRound s i)).bytes := by
  let e := exponent / 2 ^ i.val
  let square := CallSite.square.product s
  let tabled := afterSquare s
  have squareSerial := serial_effect (CallSite.square.callee s)
  have squareIndex : square.reg 18#5 = BitVec.ofNat 64 i.val :=
    (CallSite.square.product_keeps s 18#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans counter
  have squared := CallSite.square.product_value s squareSerial
  have same := (CallSite.square.product_saves_input s squareSerial).trans input
  obtain ⟨_, memory, regs⟩ := table_effect square i squareIndex checked.tableValue
  have sp : tabled.reg 2#5 = square.reg 2#5 := regs _ (by decide) (by decide)
  have inputT : savedInput tabled = original := (input_of_state sp memory).trans same
  have valueT : accumulator tabled = accumulator square := accum_of_state sp memory
  have latchMemory : (runRound s i).mem = (afterProducts s i).mem := (latch_effect _ i checked.latchIndex).2.2
  have latchSP : (runRound s i).reg 2#5 = (afterProducts s i).reg 2#5 := latch_keeps _ 2#5 (by decide)
  have outValue := accum_of_state latchSP latchMemory
  have outInput := input_of_state latchSP latchMemory
  have half : e / 2 = exponent / 2 ^ (i.val + 1) := by unfold e; rw [Nat.div_div_eq_div_mul, pow_succ]
  have prior : ProductChain original.bytes rounds (e / 2) (accumulator s).bytes := half.symm ▸ chain
  have specBit : exponent.testBit i.val = decide (e % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  cases bit : exponent.testBit i.val with
  | false =>
    have even : e % 2 = 0 := by
      have n := of_decide_eq_false (specBit.symm.trans bit)
      omega
    simp only [afterProducts, bit, Bool.false_eq_true, if_false] at outValue outInput
    refine ⟨outInput.trans inputT, ?_⟩
    rw [outValue, valueT]
    exact .square prior even squared
  | true =>
    have odd : e % 2 = 1 := of_decide_eq_true (specBit.symm.trans bit)
    simp only [afterProducts, bit, if_true] at outValue outInput
    have serial := serial_effect (CallSite.multiply.callee tabled)
    have product := CallSite.multiply.product_value tabled serial
    refine ⟨outInput.trans ((CallSite.multiply.product_saves_input tabled serial).trans inputT), ?_⟩
    rw [outValue]
    apply ProductChain.squareMultiply prior odd squared
    simpa only [CallSite.factor, inputT, valueT] using product

theorem loop_chain {base : Addr} (s : CPU) (n : Nat) (fits : n < 255)
    (pc : s.pc = base + 0x44#64) (index : s.reg 18#5 = BitVec.ofNat 64 n)
    (code : LinkedCodeLoaded base s.mem) (rights : CodeRights base s) (table : TableLoaded base s.mem)
    (aligned : base.toNat % 8 = 0) (grants : StackGrants s) {original : Words} {rounds : Nat}
    (input : savedInput s = original)
    (chain : ProductChain original.bytes rounds (exponent / 2 ^ (n + 1)) (accumulator s).bytes) :
    ProductChain original.bytes (rounds + (n + 1)) exponent (accumulator (runLoop n fits s)).bytes := by
  induction n generalizing s rounds with
  | zero =>
    have checked := round_replay s ⟨0, fits⟩ pc index code rights table aligned grants
    simpa only [runLoop, Fin.val_zero, pow_zero, Nat.div_one] using (round_chain checked index input chain).2
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have checked := round_replay s i pc index code rights table aligned grants
    obtain ⟨input', chain'⟩ := round_chain checked index input chain
    have path := checked.path
    have counter : (runRound s i).reg 18#5 = BitVec.ofNat 64 n := by
      rw [checked.index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have done := ih _ (by omega) (by simpa [i] using checked.pc) counter (path.keeps_code code)
      (path.keeps_code_rights rights) (path.keeps_table table) checked.grants input' chain'
    change ProductChain original.bytes (rounds + (n + 1 + 1)) exponent
      (accumulator (runLoop n (by omega) (runRound s i))).bytes
    rwa [show rounds + (n + 1 + 1) = (rounds + 1) + (n + 1) by omega]

end Crypto.X25519.Invert.RISCV64
