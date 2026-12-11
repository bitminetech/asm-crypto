import Proofs.X25519MulStandard.RISCV64Scale

namespace Crypto.X25519.Mul.Standard.RISCV64


open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305 (addWord addWord_add)
open Crypto.Poly1305.RISCV64 (Op execute carry_bit_right add_flag)
open Crypto.X25519.Add (Word Words addLimbs addLastCarry38 mask38)
open Crypto.X25519.MulA24 (reduceWide)
open Crypto.X25519.Add.RISCV64 (scalar frame resultWords flagValue execute_append)

private theorem ofNat_mul38 (w : Word) : BitVec.ofNat 64 (w.toNat * 38) = w * 38#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul]

private theorem encoded_mask (carry : Bool) : (flagValue carry) * 38#64 = mask38 carry := by
  cases carry <;> decide

private def prepareFold : List Op := [.mul false 28 28 17]
private def foldStep (d src : Reg) : List Op := [scalar (.add d d src) 2, .sltu 5 d src]

private theorem prepare_effect (s : CPU) (factorSet : s.reg 17#5 = 38#64) :
    let out := execute prepareFold s
    out.reg 17#5 = 38#64 ∧ out.reg 28#5 = s.reg 28#5 * 38#64 ∧ frame s out [17, 28] := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp (config := {decide := true}) [factorSet, prepareFold, scalar, execute, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero]
  · simp (config := {decide := true}) [factorSet, prepareFold, scalar, execute, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      zero, ofNat_mul38]
  · intro r untouched
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
    change r ≠ 17#5 ∧ r ≠ 28#5 at untouched
    by_cases zr : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [prepareFold, scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zr, untouched.1, untouched.2]

private theorem step_effect (s : CPU) (d src : Reg)
    (nd : d ≠ 0#5) (ns : src ≠ 0#5) (diff : d ≠ src) (nt : d ≠ 5#5) :
    let out := execute (foldStep d src) s
    let sum := addWord (s.reg d) (s.reg src) false
    (out.reg d, out.reg 5#5) = (sum.1, flagValue sum.2) := by
  simp (config := {decide := true}) [foldStep, scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, nd, ns,
    Ne.symm diff, diff, nt, Ne.symm nt, addWord_add, -BitVec.toNat_add]
  exact carry_bit_right (s.reg d) (s.reg src)

private theorem step_frame (s : CPU) (d src : Reg) :
    frame s (execute (foldStep d src) s) [d, 5] := by
  refine ⟨rfl, ?_⟩
  intro r untouched
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  change r ≠ d ∧ r ≠ 5#5 at untouched
  by_cases zr : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp [foldStep, scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zr, untouched.1, untouched.2]

attribute [local irreducible] execute in
set_option maxRecDepth 8192 in
theorem fold_top_effect (s : CPU) (factorSet : s.reg 17#5 = 38#64) :
    let out := execute foldTop s
    let data := reduceWide (resultWords s, s.reg 28#5)
    (resultWords out, out.reg 5#5) = (data.1, flagValue data.2) ∧
      out.reg 17#5 = 38#64 ∧ frame s out [5, 13, 14, 15, 16, 17, 28] := by
  let prepared := execute prepareFold s
  let p0 := execute (foldStep 13 28) prepared
  let p1 := execute (foldStep 14 5) p0
  let p2 := execute (foldStep 15 5) p1
  let p3 := execute (foldStep 16 5) p2
  let c0 := Crypto.Poly1305.addWord (s.reg 13#5) (s.reg 28#5 * 38#64) false
  let c1 := Crypto.Poly1305.addWord (s.reg 14#5) 0#64 c0.2
  let c2 := Crypto.Poly1305.addWord (s.reg 15#5) 0#64 c1.2
  let c3 := Crypto.Poly1305.addWord (s.reg 16#5) 0#64 c2.2
  obtain ⟨constant, mask, kept⟩ := prepare_effect s factorSet
  have f0 := step_frame prepared 13 28
  have f1 := step_frame p0 14 5
  have f2 := step_frame p1 15 5
  have f3 := step_frame p2 16 5
  have v0 : p0.reg 13#5 = c0.1 ∧ p0.reg 5#5 = flagValue c0.2 := by
    have h := step_effect prepared 13 28 (by decide) (by decide) (by decide) (by decide)
    have input : prepared.reg 13#5 = s.reg 13#5 := kept.2 _ (by decide)
    change (p0.reg 13#5, p0.reg 5#5) =
      ((addWord (prepared.reg 13#5) (prepared.reg 28#5) false).1,
        flagValue (addWord (prepared.reg 13#5) (prepared.reg 28#5) false).2) at h
    rw [input, mask] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have v1 : p1.reg 14#5 = c1.1 ∧ p1.reg 5#5 = flagValue c1.2 := by
    have h := step_effect p0 14 5 (by decide) (by decide) (by decide) (by decide)
    have input : p0.reg 14#5 = s.reg 14#5 := (f0.2 _ (by decide)).trans (kept.2 _ (by decide))
    change (p1.reg 14#5, p1.reg 5#5) =
      ((addWord (p0.reg 14#5) (p0.reg 5#5) false).1,
        flagValue (addWord (p0.reg 14#5) (p0.reg 5#5) false).2) at h
    rw [input, v0.2, flagValue, add_flag] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have v2 : p2.reg 15#5 = c2.1 ∧ p2.reg 5#5 = flagValue c2.2 := by
    have h := step_effect p1 15 5 (by decide) (by decide) (by decide) (by decide)
    have input : p1.reg 15#5 = s.reg 15#5 :=
      (f1.2 _ (by decide)).trans ((f0.2 _ (by decide)).trans (kept.2 _ (by decide)))
    change (p2.reg 15#5, p2.reg 5#5) =
      ((addWord (p1.reg 15#5) (p1.reg 5#5) false).1,
        flagValue (addWord (p1.reg 15#5) (p1.reg 5#5) false).2) at h
    rw [input, v1.2, flagValue, add_flag] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have v3 : p3.reg 16#5 = c3.1 ∧ p3.reg 5#5 = flagValue c3.2 := by
    have h := step_effect p2 16 5 (by decide) (by decide) (by decide) (by decide)
    have input : p2.reg 16#5 = s.reg 16#5 := (f2.2 _ (by decide)).trans
      ((f1.2 _ (by decide)).trans ((f0.2 _ (by decide)).trans (kept.2 _ (by decide))))
    change (p3.reg 16#5, p3.reg 5#5) =
      ((addWord (p2.reg 16#5) (p2.reg 5#5) false).1,
        flagValue (addWord (p2.reg 16#5) (p2.reg 5#5) false).2) at h
    rw [input, v2.2, flagValue, add_flag] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have l0 : p3.reg 13#5 = c0.1 := (f3.2 _ (by decide)).trans
    ((f2.2 _ (by decide)).trans ((f1.2 _ (by decide)).trans v0.1))
  have l1 : p3.reg 14#5 = c1.1 := (f3.2 _ (by decide)).trans ((f2.2 _ (by decide)).trans v1.1)
  have l2 : p3.reg 15#5 = c2.1 := (f3.2 _ (by decide)).trans v2.1
  have seq : execute foldTop s = p3 := by
    have code : foldTop = prepareFold ++ foldStep 13 28 ++ foldStep 14 5 ++ foldStep 15 5 ++ foldStep 16 5 := rfl
    simp only [code, execute_append, p3, p2, p1, p0, prepared]
  have held (r : Reg) (outside : r ∉ [5, 13, 14, 15, 16]) : p3.reg r = prepared.reg r := by
    have sub (d : Reg) (member : d ∈ [13#5, 14#5, 15#5, 16#5]) : r ∉ [d, 5] := by
      intro hit
      apply outside
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member hit ⊢
      rcases member with rfl | rfl | rfl | rfl <;> rcases hit with rfl | rfl <;> simp
    exact (f3.2 r (sub 16 (by decide))).trans ((f2.2 r (sub 15 (by decide))).trans
      ((f1.2 r (sub 14 (by decide))).trans (f0.2 r (sub 13 (by decide)))))
  dsimp only
  rw [seq]
  change (resultWords p3, p3.reg 5#5) = ((⟨c0.1, c1.1, c2.1, c3.1⟩ : Words), flagValue c3.2) ∧ _
  refine ⟨?_, (held 17 (by decide)).trans constant,
    f3.1.trans (f2.1.trans (f1.1.trans (f0.1.trans kept.1))), ?_⟩
  · simp only [resultWords, l0, l1, l2, v3.1, v3.2]
  · intro r outside
    exact (held r (fun h => outside (List.mem_append_left [17, 28] h))).trans
      (kept.2 r (fun h => outside (List.mem_append_right [5, 13, 14, 15, 16] h)))

set_option maxRecDepth 8192 in
theorem fold_last_effect (s : CPU) (carry : Bool)
    (factorSet : s.reg 17#5 = 38#64) (encoded : s.reg 5#5 = flagValue carry) :
    let out := execute foldLast s
    resultWords out = addLastCarry38 (resultWords s, carry) ∧ frame s out [5, 13] := by
  refine ⟨?_, rfl, ?_⟩
  · simp (config := {decide := true}) [foldLast, add, scalar, execute, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, resultWords, addLastCarry38, ofNat_mul38,
      factorSet, encoded, encoded_mask]
  · intro r untouched
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
    change r ≠ 5#5 ∧ r ≠ 13#5 at untouched
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [foldLast, add, scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        zero, untouched.1, untouched.2]

end Crypto.X25519.Mul.Standard.RISCV64
