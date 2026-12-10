import Proofs.Ed25519Add.RISCV64Carry
import Proofs.Ed25519Add.RISCV64Frames
import Proofs.X25519Add.FieldLayout

namespace Crypto.Ed25519.Add.RISCV64

open Crypto.X25519.Add
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305 (addWord addWord_add)
open Crypto.Poly1305.RISCV64 (Op execute carry_bit_right add_flag)

def resultWords (s : CPU) : Words := ⟨s.reg 13#5, s.reg 14#5, s.reg 15#5, s.reg 16#5⟩

def memoryWords (s : CPU) (a : Addr) : Words :=
  ⟨s.mem.read64 a, s.mem.read64 (a + 8), s.mem.read64 (a + 16), s.mem.read64 (a + 24)⟩

set_option maxRecDepth 8192 in
theorem load_effect (s : CPU) :
    let out := execute loads s
    resultWords out = memoryWords s (s.reg 10#5) ∧ out.reg 29#5 = 0 ∧
      frame s out [13, 14, 15, 16, 29] := by
  have unchanged : frame s (execute loads s) [13, 14, 15, 16, 29] := by
    refine ⟨?_, ?_⟩
    · simp [loads, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load]
    · intro r outside
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
      change r ≠ 13#5 ∧ r ≠ 14#5 ∧ r ≠ 15#5 ∧ r ≠ 16#5 ∧ r ≠ 29#5 at outside
      by_cases zero : r = 0#5
      · subst r
        exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · simp [loads, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
          Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
          zero, outside.1, outside.2.1, outside.2.2.1, outside.2.2.2.1, outside.2.2.2.2]
  refine ⟨?_, ?_, unchanged⟩ <;>
    simp (config := {decide := true}) [loads, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      resultWords, memoryWords]

private theorem sum_word_inputs (s : CPU) (i : Fin 4) (off : Addr) (carry : Bool)
    (carryIn : s.reg 29#5 = flagValue carry) (left right : Word)
    (leftIn : s.reg (sumReg i) = left) (rightIn : s.mem.read64 (s.reg 11#5 + off) = right) :
    let out := execute (sumWord (sumReg i) off) s
    out.reg (sumReg i) = (addWord left right carry).1 ∧
      out.reg 29#5 = flagValue (addWord left right carry).2 := by
  have h := sum_word s i off carry carryIn
  have h' := congrArg₂ (fun a b => addWord a b carry) leftIn rightIn
  exact ⟨(congrArg Prod.fst h).trans (congrArg Prod.fst h'),
    (congrArg Prod.snd h).trans (congrArg (flagValue ∘ Prod.snd) h')⟩

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem sum_effect (s : CPU) (zero : s.reg 29#5 = flagValue false) :
    let out := execute sum s
    let result := addLimbs (resultWords s) (memoryWords s (s.reg 11#5))
    (resultWords out, out.reg 29#5) = (result.1, flagValue result.2) ∧
      frame s out [5, 7, 13, 14, 15, 16, 29] := by
  let p0 := execute (sumWord 13#5 0) s
  let p1 := execute (sumWord 14#5 8) p0
  let p2 := execute (sumWord 15#5 16) p1
  let p3 := execute (sumWord 16#5 24) p2
  let a := resultWords s
  let b := memoryWords s (s.reg 11#5)
  let w0 := addWord a.low b.low false
  let w1 := addWord a.midLow b.midLow w0.2
  let w2 := addWord a.midHigh b.midHigh w1.2
  let w3 := addWord a.high b.high w2.2
  have keep0 := sumWord_frame s 13 0
  have keep1 := sumWord_frame p0 14 8
  have keep2 := sumWord_frame p1 15 16
  have keep3 := sumWord_frame p2 16 24
  have v0 : p0.reg 13#5 = w0.1 ∧ p0.reg 29#5 = flagValue w0.2 :=
    sum_word_inputs s 0 0 false zero a.low b.low rfl (by simp [b, memoryWords])
  have src0 : p0.reg 11#5 = s.reg 11#5 := keep0.2 _ (by decide)
  have src1 : p1.reg 11#5 = s.reg 11#5 := (keep1.2 _ (by decide)).trans src0
  have src2 : p2.reg 11#5 = s.reg 11#5 := (keep2.2 _ (by decide)).trans src1
  have mem0 : p0.mem = s.mem := keep0.1
  have mem1 : p1.mem = s.mem := keep1.1.trans mem0
  have mem2 : p2.mem = s.mem := keep2.1.trans mem1
  have left1 : p0.reg 14#5 = a.midLow := keep0.2 _ (by decide)
  have left2 : p1.reg 15#5 = a.midHigh := (keep1.2 _ (by decide)).trans (keep0.2 _ (by decide))
  have left3 : p2.reg 16#5 = a.high :=
    (keep2.2 _ (by decide)).trans ((keep1.2 _ (by decide)).trans (keep0.2 _ (by decide)))
  have right1 : p0.mem.read64 (p0.reg 11#5 + 8) = b.midLow := by rw [mem0, src0]; rfl
  have right2 : p1.mem.read64 (p1.reg 11#5 + 16) = b.midHigh := by rw [mem1, src1]; rfl
  have right3 : p2.mem.read64 (p2.reg 11#5 + 24) = b.high := by rw [mem2, src2]; rfl
  have v1 : p1.reg 14#5 = w1.1 ∧ p1.reg 29#5 = flagValue w1.2 :=
    sum_word_inputs p0 1 8 w0.2 v0.2 a.midLow b.midLow left1 right1
  have v2 : p2.reg 15#5 = w2.1 ∧ p2.reg 29#5 = flagValue w2.2 :=
    sum_word_inputs p1 2 16 w1.2 v1.2 a.midHigh b.midHigh left2 right2
  have v3 : p3.reg 16#5 = w3.1 ∧ p3.reg 29#5 = flagValue w3.2 :=
    sum_word_inputs p2 3 24 w2.2 v2.2 a.high b.high left3 right3
  have eq0 : p3.reg 13#5 = w0.1 :=
    (keep3.2 13#5 (by decide)).trans ((keep2.2 13#5 (by decide)).trans ((keep1.2 13#5 (by decide)).trans v0.1))
  have eq1 : p3.reg 14#5 = w1.1 :=
    (keep3.2 14#5 (by decide)).trans ((keep2.2 14#5 (by decide)).trans v1.1)
  have eq2 : p3.reg 15#5 = w2.1 := (keep3.2 15#5 (by decide)).trans v2.1
  have seq : execute sum s = p3 := by
    simp only [sum, List.append_assoc, execute_append, p3, p2, p1, p0]
    rfl
  dsimp only
  rw [seq]
  change (resultWords p3, p3.reg 29#5) = ((⟨w0.1, w1.1, w2.1, w3.1⟩ : Words), flagValue w3.2) ∧ _
  refine ⟨?_, ⟨keep3.1.trans (keep2.1.trans (keep1.1.trans keep0.1)), ?_⟩⟩
  · simp only [resultWords, eq0, eq1, eq2, v3.1, v3.2]
  · intro r outside
    have exclude : ∀ d ∈ [13#5, 14#5, 15#5, 16#5], r ∉ [d, 5, 7, 29] := by
      intro d hd h
      apply outside
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hd ⊢
      rcases hd with rfl | rfl | rfl | rfl <;> rcases h with rfl | rfl | rfl | rfl <;> simp
    exact (keep3.2 r (exclude 16 (by decide))).trans ((keep2.2 r (exclude 15 (by decide))).trans
      ((keep1.2 r (exclude 14 (by decide))).trans (keep0.2 r (exclude 13 (by decide)))))

def writeWords (s : CPU) (p : Addr) (w : Words) : Arm64.Memory :=
  (((s.mem.write64 p w.low).write64 (p + 8) w.midLow).write64 (p + 16) w.midHigh).write64
    (p + 24) w.high

set_option maxRecDepth 8192 in
theorem stores_effect (s : CPU) :
    let out := execute (stores ++ [scalar (.addi 10 0 0) 4, scalar .ret 2]) s
    out.mem = writeWords s (s.reg 12#5) (resultWords s) ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) ∧ out.reg 10#5 = 0 := by
  simp (config := {decide := true}) [stores, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    writeWords, resultWords]
  simp [Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]

end Crypto.Ed25519.Add.RISCV64
