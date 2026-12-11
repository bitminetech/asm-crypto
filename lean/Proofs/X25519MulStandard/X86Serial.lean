import Proofs.X25519MulStandard.X86Entry
import Proofs.X25519MulStandard.X86StackEnd
import Proofs.X25519MulStandard.X86Reduction

namespace Crypto.X25519.Mul.Standard.X86_64


open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.Poly1305.X86_64 (execute_append save_word_effect)
open Crypto.X25519.Add (Word Words ofLE_words addLastCarry38)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.MulA24 (reduceWide)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

def inputA (s : Cpu) : Words := memoryWords s (s.regs.get .rsi)

def inputB (s : Cpu) : Words := memoryWords s (s.regs.get .rdi)

def productStack (s : Cpu) : Mem :=
  writes s.mem (stackBase s) (productWord (inputA s) (inputB s)) 8

def answer (s : Cpu) : Words :=
  addLastCarry38 (reduceWide (addScaledLow (lowProductWords (inputA s) (inputB s))
    (highProductWords (inputA s) (inputB s))))

theorem answer_reference (s : Cpu) :
    RepresentsProduct (inputA s).bytes (inputB s).bytes (answer s).bytes := by
  unfold RepresentsProduct answer
  rw [ofLE_words, finish_scaled_value, product_words_value, reduction_residue]
  simp only [productReference, ofLE_words]

def nthWord (w : Words) : Nat → Word
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

theorem result_store (s : Cpu) (live : s.ms = none) :
    let t := execute stores s
    t.mem = writes s.mem (s.regs.get .rdi) (nthWord (outputWords s)) 4 ∧
      t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none := by
  simp only [stores, execute, List.foldl_cons, List.foldl_nil]
  rw [save_word_effect (src := .r8), save_word_effect (src := .r9),
    save_word_effect (src := .r10), save_word_effect (src := .rcx)] <;> try exact live
  exact ⟨rfl, rfl, live⟩

theorem stack_loads (s : Cpu) (m : Mem) (p : Word) (a b : Words)
    (memory : s.mem = writes m p (productWord a b) 8) (stack : s.regs.get .rsp = p) :
    memoryWords s p = lowProductWords a b ∧ memoryWords s (p + 32) = highProductWords a b := by
  have word (i : Fin 8) := load_stack_word m p (productWord a b) 8 i.val i.isLt (by decide)
  have w0 := word 0
  have w1 := word 1
  have w2 := word 2
  have w3 := word 3
  have w4 := word 4
  have w5 := word 5
  have w6 := word 6
  have w7 := word 7
  simp (config := {decide := true}) at w0 w1 w2 w3 w4 w5 w6 w7
  simp [memoryWords, memory, lowProductWords, highProductWords, BitVec.add_assoc, w0, w1, w2, w3,
    w4, w5, w6, w7]

def body : List Instr := entry ++ product ++ scaledHigh ++ addLow ++ foldTop ++ foldLast ++ stores ++ [restore, returnOK]

theorem program_body : program = body ++ [returnInstr] := by
  simp only [program, body, exit, List.append_assoc]
  rfl

structure BodyResult (s t : Cpu) : Prop where
  memory : t.mem = writes (productStack s) (s.regs.get .rdx) (nthWord (answer s)) 4
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  success : t.regs.get .rax = 0

private theorem execute_one (i : Instr) (s : Cpu) : execute [i] s = step i s := rfl

attribute [local irreducible] execute

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem body_effect (s : Cpu) (live : s.ms = none)
    (leftOutside : SpanOutside (s.regs.get .rsi) (stackBase s))
    (rightOutside : SpanOutside (s.regs.get .rdi) (stackBase s)) :
    BodyResult s (execute body s) := by
  let a := execute entry s
  let p := execute product a
  let q := execute scaledHigh p
  let r := execute addLow q
  let t := execute foldTop r
  let u := execute foldLast t
  let v := execute stores u
  have started := entry_effect s live
  have separated : SeparateScratch a := by
    constructor
    · rw [started.left, started.stack]
      exact leftOutside
    · rw [started.right, started.stack]
      exact rightOutside
  obtain ⟨pMem, pSP, pDst, pLive⟩ := product_effect a started.zero started.live separated
  have startMemory : a.mem = s.mem := started.memory
  have startLeft : a.regs.get .rsi = s.regs.get .rsi := started.left
  have startRight : a.regs.get .rcx = s.regs.get .rdi := started.right
  have aLeft : leftWords a = inputA s := by
    simp [inputA, leftWords, leftWord, memoryWords, startMemory, startLeft]
  have aRight : rightWords a = inputB s := by
    simp [inputB, rightWords, rightWord, memoryWords, startMemory, startRight]
  have prodMem : p.mem = productStack s := by
    rw [pMem, started.memory, started.stack, aLeft, aRight]
    rfl
  have prodSP : p.regs.get .rsp = stackBase s := pSP.trans started.stack
  obtain ⟨lo, hi⟩ := stack_loads p s.mem (stackBase s) (inputA s) (inputB s) prodMem prodSP
  obtain ⟨qValue, qFrame⟩ := scale_effect p pLive
  obtain ⟨rValue, rFrame⟩ := low_effect q qFrame.live
  have loRead : memoryWords q (q.regs.get .rsp) = lowProductWords (inputA s) (inputB s) := by
    rw [qFrame.stack, prodSP]
    have same : q.mem = p.mem := qFrame.memory
    simp only [memoryWords, same] at lo ⊢
    exact lo
  have qExact : wideRegisters q = scale38Limbs (highProductWords (inputA s) (inputB s)) := by
    rw [qValue, prodSP, hi]
  have rExact : wideRegisters r =
      addScaledLow (lowProductWords (inputA s) (inputB s)) (highProductWords (inputA s) (inputB s)) := by
    have qLo := congrArg Prod.fst qExact
    have qHi := congrArg Prod.snd qExact
    change outputWords q = _ at qLo
    change q.regs.get .rdx = _ at qHi
    rw [rValue, qLo, qHi, loRead]
    rfl
  obtain ⟨tValue, tFrame⟩ := top_effect r rFrame.live
  obtain ⟨uValue, uFrame⟩ := last_effect t tFrame.live
  obtain ⟨vMem, vSP, vLive⟩ := result_store u uFrame.live
  have written : v.mem = writes (productStack s) (s.regs.get .rdx) (nthWord (answer s)) 4 := by
    rw [vMem, uFrame.memory, tFrame.memory, rFrame.memory, qFrame.memory,
      uFrame.target, tFrame.target, rFrame.target, qFrame.target, pDst, started.target,
      prodMem, uValue, tValue, rExact]
    rfl
  have raised : v.regs.get .rsp = stackBase s :=
    vSP.trans (uFrame.stack.trans (tFrame.stack.trans (rFrame.stack.trans (qFrame.stack.trans prodSP))))
  unfold body
  simp only [execute_append]
  rw [show [restore, returnOK] = [restore] ++ [returnOK] from rfl, execute_append, execute_one, execute_one]
  let restored := step restore v
  have rLive : restored.ms = none := by
    rw [show restored = step restore v from rfl, restore_effect v vLive]
    exact vLive
  have rStack : restored.regs.get .rsp = s.regs.get .rsp := by
    rw [show restored = step restore v from rfl, restore_effect v vLive,
      Regs.get_set_same, raised, stackBase, BitVec.sub_add_cancel]
  have rMem : restored.mem = v.mem := by
    rw [show restored = step restore v from rfl, restore_effect v vLive]
  change BodyResult s (step returnOK restored)
  rw [returnOK, step_xor_reg_reg .d _ _ rLive]
  simp only [BitVec.xor_self]
  exact ⟨rMem.trans written, by simpa only [Cpu.setReg, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)] using rStack,
    rLive, by simp [Regs.get_set_same, Value.writeView, Value.trunc]⟩

structure SerialResult (s t : Cpu) : Prop where
  memory : t.mem = writes (productStack s) (s.regs.get .rdx) (nthWord (answer s)) 4
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  returns : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : t.ms = none
  success : t.regs.get .rax = 0

theorem serial_effect (s : Cpu) (live : s.ms = none)
    (leftOutside : SpanOutside (s.regs.get .rsi) (stackBase s))
    (rightOutside : SpanOutside (s.regs.get .rdi) (stackBase s))
    (returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (linkOutside : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rdx).toNat) :
    SerialResult s (execute program s) := by
  let a := execute body s
  have result := body_effect s live leftOutside rightOutside
  have result : BodyResult s a := result
  have linkApart (i : Fin 8) : 64 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - stackBase s).toNat := by
    let sp := s.regs.get .rsp
    let j := BitVec.ofNat 64 i.val
    have delta : sp + j - (sp - 72#64) = j + 72#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc
        _ = (sp + -sp) + (j + 72#64) := by ac_rfl
        _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]
    change 64 ≤ (sp + j - (sp - 72#64)).toNat
    rw [delta, BitVec.toNat_add]
    have h := i.isLt
    simp only [j, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64)]
    omega
  have link : a.mem.readSize .q (a.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [result.stack, result.memory, byteView_read64, byteView_read64, writes_byteView, productStack, writes_byteView]
    exact read64_eq_of_cells _ (fun i => (writeWords_outside _ _ _ _ _ (linkOutside i)).trans
      (writeWords_outside _ _ _ _ _ (linkApart i)))
  have active : a.ms = none := result.live
  have running : a.stopped = false := by simp [Cpu.stopped, active]
  rw [program_body, execute_append, execute_one]
  change SerialResult s (step returnInstr a)
  rw [return_effect a running (link.symm ▸ returnCanonical)]
  refine ⟨result.memory, ?_, link, result.live, ?_⟩
  · rw [Regs.get_set_same, result.stack]
  · simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rax)] using result.success

end Crypto.X25519.Mul.Standard.X86_64
