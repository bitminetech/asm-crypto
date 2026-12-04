import Proofs.X25519Invert.X86Loop
import Proofs.X25519Invert.ARM64EntryValue

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.X25519.Mul.X86_64 (SerialResult nthWord answer inputA inputB productStack writes writes_byteView)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

def accumulator (s : Cpu) := memoryWords s (s.regs.get .rsp + 32#64)
def savedInput (s : Cpu) := memoryWords s (s.regs.get .rsp)

def CallSite.factor : CallSite → Cpu → Words
  | .square => accumulator
  | .multiply => savedInput

private theorem words_view (s : Cpu) (p : Val) : memoryWords s p = readWords (byteView s.mem) p := by
  simp [memoryWords, readWords, byteView_read64]

private theorem product_stack {site : CallSite} {s : Cpu} (args : CalleeArgs site s)
    (effect : SerialResult (site.callee s) (site.product s)) : (site.product s).regs.get .rsp = s.regs.get .rsp := by
  rw [effect.stack, args.stack, BitVec.sub_add_cancel]

theorem CallSite.product_value (site : CallSite) (s : Cpu) (args : CalleeArgs site s)
    (effect : SerialResult (site.callee s) (site.product s)) :
    RepresentsProduct (accumulator s).bytes (site.factor s).bytes (accumulator (site.product s)).bytes := by
  have wrote : accumulator (site.product s) = answer (site.callee s) := by
    unfold accumulator
    rw [words_view, product_stack args effect, effect.memory, args.dst, writes_byteView]
    have stores : writeWords (byteView (productStack (site.callee s))) (s.regs.get .rsp + 32#64)
        (nthWord (answer (site.callee s))) 4 =
        storeWords (byteView (productStack (site.callee s))) (s.regs.get .rsp + 32#64) (answer (site.callee s)) := by
      simp [writeWords, storeWords, nthWord]
    rw [stores]
    exact ARM64.read_store _ _ _
  have reference := Crypto.X25519.Mul.X86_64.answer_reference (site.callee s)
  unfold inputA inputB at reference
  rw [args.left, args.right] at reference
  have word (w : Nat) (bounded : w < 64) (offset : Val) (fit : offset = 0#64 ∨ offset = 32#64) :
      (site.callee s).mem.readSize .q (s.regs.get .rsp + offset + BitVec.ofNat 64 w) =
      s.mem.readSize .q (s.regs.get .rsp + offset + BitVec.ofNat 64 w) := by
    rw [byteView_read64, byteView_read64, args.writesLink, byteView_write64]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    have translation (sp off : BitVec 64) : (sp + off - (sp - 8#64)) = off + 8#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc
        _ = (sp + -sp) + (off + 8#64) := by ac_rfl
        _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]
    have outside : 8 ≤ (s.regs.get .rsp + offset + BitVec.ofNat 64 w + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 8#64)).toNat := by
      rw [BitVec.add_assoc (s.regs.get .rsp), BitVec.add_assoc (s.regs.get .rsp), translation]
      rcases fit with rfl | rfl
      all_goals
        simp only [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_ofNat]
        have := j.isLt
        omega
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ outside
  have original (off : Val) (fit : off = 0#64 ∨ off = 32#64) :
      memoryWords (site.callee s) (s.regs.get .rsp + off) = memoryWords s (s.regs.get .rsp + off) := by
    have a := word 0 (by decide) off fit
    have b := word 8 (by decide) off fit
    have c := word 16 (by decide) off fit
    have d := word 24 (by decide) off fit
    simp only [memoryWords]
    change _ = _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at a
    exact congrArg₂ (fun lo (rest : Val × Val × Val) => (⟨lo, rest.1, rest.2.1, rest.2.2⟩ : Words)) a
      (congrArg₂ Prod.mk b (congrArg₂ Prod.mk c d))
  rw [wrote]
  rw [original 32#64 (.inr rfl)] at reference
  cases site
  · simp only [CallSite.rightOffset] at reference
    rw [original 32#64 (.inr rfl)] at reference
    exact reference
  · simp only [CallSite.rightOffset] at reference
    rw [original 0#64 (.inl rfl)] at reference
    simpa only [CallSite.factor, accumulator, savedInput, CallSite.rightOffset, BitVec.add_zero] using reference

theorem CallSite.product_frame (site : CallSite) (s : Cpu) (args : CalleeArgs site s)
    (effect : SerialResult (site.callee s) (site.product s)) (p : Val)
    (scratch : 64 ≤ (p - (s.regs.get .rsp - 80#64)).toNat)
    (link : 8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat)
    (output : 32 ≤ (p - (s.regs.get .rsp + 32#64)).toNat) :
    (byteView (site.product s).mem).cells p = (byteView s.mem).cells p := by
  rw [effect.memory, args.dst, writes_byteView, writeWords_outside _ _ _ _ _ output, productStack,
    writes_byteView, args.scratch, writeWords_outside _ _ _ _ _ scratch, args.writesLink, byteView_write64]
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ link

private theorem saved_input_ranges (sp : BitVec 64) (n : Nat) (fits : n < 32) :
    64 ≤ ((sp + BitVec.ofNat 64 n) - (sp - 80#64)).toNat ∧
      8 ≤ ((sp + BitVec.ofNat 64 n) - (sp - 8#64)).toNat ∧
      32 ≤ ((sp + BitVec.ofNat 64 n) - (sp + 32#64)).toNat := by
  have index : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have backwards (d : BitVec 64) : (sp + BitVec.ofNat 64 n) - (sp - d) = BitVec.ofNat 64 n + d := by
    rw [BitVec.sub_eq_add_neg sp, ARM64.translated_difference, BitVec.sub_eq_add_neg, BitVec.neg_neg]
  rw [backwards, backwards, ARM64.translated_difference, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_sub, index]
  change 64 ≤ (n + 80) % 2^64 ∧ 8 ≤ (n + 8) % 2^64 ∧ 32 ≤ (2^64 - 32 + n) % 2^64
  rw [Nat.mod_eq_of_lt (by omega : n + 80 < 2^64), Nat.mod_eq_of_lt (by omega : n + 8 < 2^64),
    Nat.mod_eq_of_lt (by omega : 2^64 - 32 + n < 2^64)]
  omega

theorem CallSite.product_saves_input (site : CallSite) (s : Cpu) (args : CalleeArgs site s)
    (effect : SerialResult (site.callee s) (site.product s)) : savedInput (site.product s) = savedInput s := by
  unfold savedInput
  rw [product_stack args effect, words_view, words_view]
  apply ARM64.readWords_of_cells
  intro n hn
  obtain ⟨scratch, link, output⟩ := saved_input_ranges (s.regs.get .rsp) n hn
  exact site.product_frame s args effect _ scratch link output

private theorem accum_of_state {s out : Cpu} (sp : out.regs.get .rsp = s.regs.get .rsp) (mem : out.mem = s.mem) :
    accumulator out = accumulator s := by simp only [accumulator, memoryWords, sp, mem]

private theorem input_of_state {s out : Cpu} (sp : out.regs.get .rsp = s.regs.get .rsp) (mem : out.mem = s.mem) :
    savedInput out = savedInput s := by simp only [savedInput, memoryWords, sp, mem]

attribute [local irreducible] runRound afterSquare CallSite.product

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem round_chain {base : Val} {a : Authority} {s : Cpu} {i : Fin 255} (checked : RoundExit base a s i)
    {original : Words} {rounds : Nat} (saved : savedInput s = original)
    (chain : ProductChain original.bytes rounds (exponent / 2 ^ (i.val + 1)) (accumulator s).bytes) :
    savedInput (runRound s i) = original ∧
      ProductChain original.bytes (rounds + 1) (exponent / 2 ^ i.val) (accumulator (runRound s i)).bytes := by
  let e := exponent / 2 ^ i.val
  let tabled := afterSquare s
  have squared := CallSite.square.product_value s checked.squareArgs checked.squareSerial
  have kept := (CallSite.square.product_saves_input s checked.squareArgs checked.squareSerial).trans saved
  have sInput : savedInput tabled = original := (input_of_state checked.tableStack checked.tableMemory).trans kept
  have sValue := accum_of_state checked.tableStack checked.tableMemory
  have outInput := input_of_state checked.latchStack checked.latchMemory
  have outValue := accum_of_state checked.latchStack checked.latchMemory
  have half : e / 2 = exponent / 2 ^ (i.val + 1) := by unfold e; rw [Nat.div_div_eq_div_mul, pow_succ]
  have prior : ProductChain original.bytes rounds (e / 2) (accumulator s).bytes := half.symm ▸ chain
  have specBit : exponent.testBit i.val = decide (e % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  cases bit : exponent.testBit i.val with
  | false =>
    have even : e % 2 = 0 := by have h := of_decide_eq_false (specBit.symm.trans bit); omega
    simp only [afterProducts, bit, Bool.false_eq_true, if_false] at outInput outValue
    refine ⟨outInput.trans sInput, ?_⟩
    rw [outValue, sValue]
    exact .square prior even squared
  | true =>
    have odd : e % 2 = 1 := of_decide_eq_true (specBit.symm.trans bit)
    simp only [afterProducts, bit, if_true] at outInput outValue
    obtain ⟨args, serial⟩ := checked.optionalProduct bit
    have product := CallSite.multiply.product_value tabled args serial
    refine ⟨outInput.trans ((CallSite.multiply.product_saves_input tabled args serial).trans sInput), ?_⟩
    rw [outValue]
    apply ProductChain.squareMultiply prior odd squared
    change RepresentsProduct (accumulator tabled).bytes (savedInput tabled).bytes _ at product
    rw [sInput, sValue] at product
    exact product

theorem loop_chain {base : Val} {a : Authority} (s : Cpu) (n : Nat) (fits : n < 255)
    (pc : s.rip = base + 0x5d#64) (index : s.regs.get .r12 = BitVec.ofNat 64 n) (live : s.ms = none)
    (code : CodeState base s) (rights : CodeRights base a) (tr : TableRights base a) (grants : StackGrants a s)
    {original : Words} {rounds : Nat} (input : savedInput s = original)
    (chain : ProductChain original.bytes rounds (exponent / 2 ^ (n + 1)) (accumulator s).bytes) :
    ProductChain original.bytes (rounds + (n + 1)) exponent (accumulator (runLoop n fits s)).bytes := by
  induction n generalizing s rounds with
  | zero =>
    have checked := round_replay s ⟨0, fits⟩ pc index live code rights tr grants
    simpa only [runLoop, Fin.val_zero, pow_zero, Nat.div_one] using (round_chain checked input chain).2
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have checked := round_replay s i pc index live code rights tr grants
    obtain ⟨input', chain'⟩ := round_chain checked input chain
    have path := checked.path
    have counter : (runRound s i).regs.get .r12 = BitVec.ofNat 64 n := by
      rw [checked.index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have newGrants : StackGrants a (runRound s i) := by
      cases grants
      constructor <;> rw [checked.stack] <;> assumption
    have done := ih _ (by omega) (by simpa [i] using checked.pc) counter checked.live
      (path.keeps_images code rights tr) newGrants input' chain'
    change ProductChain original.bytes (rounds + (n + 1 + 1)) exponent
      (accumulator (runLoop n (by omega) (runRound s i))).bytes
    rwa [show rounds + (n + 1 + 1) = (rounds + 1) + (n + 1) by omega]

end Crypto.X25519.Invert.X86_64
