import Proofs.Ed25519Add.RISCV64Serial

namespace Crypto.Ed25519.Add.RISCV64

open Crypto.X25519.Add
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.RISCV64 (execute add_flag)

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem fold_effect (s : CPU) (carry : Bool) (encoded : s.reg 29#5 = flagValue carry) :
    let out := execute fold s
    let result := addCarry38 (resultWords s, carry)
    (resultWords out, out.reg 29#5) = (result.1, flagValue result.2) ∧
      frame s out [13, 14, 15, 16, 29] := by
  let initial := execute mask s
  let p0 := execute (foldWord 13#5) initial
  let p1 := execute (foldWord 14#5) p0
  let p2 := execute (foldWord 15#5) p1
  let p3 := execute (foldWord 16#5) p2
  let w0 := addWord (s.reg 13#5) (mask38 carry) false
  let w1 := addWord (s.reg 14#5) 0 w0.2
  let w2 := addWord (s.reg 15#5) 0 w1.2
  let w3 := addWord (s.reg 16#5) 0 w2.2
  have keptMask := mask_frame s
  have maskSet := mask_effect s carry encoded
  have keep0 := foldWord_frame initial 13
  have keep1 := foldWord_frame p0 14
  have keep2 := foldWord_frame p1 15
  have keep3 := foldWord_frame p2 16
  have v0 : p0.reg 13#5 = w0.1 ∧ p0.reg 29#5 = flagValue w0.2 := by
    have h := fold_word initial 0
    have source : initial.reg 13#5 = s.reg 13#5 := keptMask.2 _ (by decide)
    change initial.reg 29#5 = mask38 carry at maskSet
    change (p0.reg 13#5, p0.reg 29#5) =
      ((addWord (initial.reg 13#5) (initial.reg 29#5) false).1,
        flagValue (addWord (initial.reg 13#5) (initial.reg 29#5) false).2) at h
    rw [source, maskSet] at h
    simpa only [Prod.mk.injEq] using h
  have v1 : p1.reg 14#5 = w1.1 ∧ p1.reg 29#5 = flagValue w1.2 := by
    have h := fold_word p0 1
    have source : p0.reg 14#5 = s.reg 14#5 :=
      (keep0.2 _ (by decide)).trans (keptMask.2 _ (by decide))
    change (p1.reg 14#5, p1.reg 29#5) =
      ((addWord (p0.reg 14#5) (p0.reg 29#5) false).1,
        flagValue (addWord (p0.reg 14#5) (p0.reg 29#5) false).2) at h
    rw [source, v0.2, flagValue, add_flag] at h
    simpa only [Prod.mk.injEq] using h
  have v2 : p2.reg 15#5 = w2.1 ∧ p2.reg 29#5 = flagValue w2.2 := by
    have h := fold_word p1 2
    have source : p1.reg 15#5 = s.reg 15#5 :=
      (keep1.2 _ (by decide)).trans ((keep0.2 _ (by decide)).trans (keptMask.2 _ (by decide)))
    change (p2.reg 15#5, p2.reg 29#5) =
      ((addWord (p1.reg 15#5) (p1.reg 29#5) false).1,
        flagValue (addWord (p1.reg 15#5) (p1.reg 29#5) false).2) at h
    rw [source, v1.2, flagValue, add_flag] at h
    simpa only [Prod.mk.injEq] using h
  have v3 : p3.reg 16#5 = w3.1 ∧ p3.reg 29#5 = flagValue w3.2 := by
    have h := fold_word p2 3
    have source : p2.reg 16#5 = s.reg 16#5 :=
      (keep2.2 _ (by decide)).trans ((keep1.2 _ (by decide)).trans
        ((keep0.2 _ (by decide)).trans (keptMask.2 _ (by decide))))
    change (p3.reg 16#5, p3.reg 29#5) =
      ((addWord (p2.reg 16#5) (p2.reg 29#5) false).1,
        flagValue (addWord (p2.reg 16#5) (p2.reg 29#5) false).2) at h
    rw [source, v2.2, flagValue, add_flag] at h
    simpa only [Prod.mk.injEq] using h
  have eq0 : p3.reg 13#5 = w0.1 :=
    (keep3.2 13#5 (by decide)).trans ((keep2.2 13#5 (by decide)).trans ((keep1.2 13#5 (by decide)).trans v0.1))
  have eq1 : p3.reg 14#5 = w1.1 :=
    (keep3.2 14#5 (by decide)).trans ((keep2.2 14#5 (by decide)).trans v1.1)
  have eq2 : p3.reg 15#5 = w2.1 := (keep3.2 15#5 (by decide)).trans v2.1
  have seq : execute fold s = p3 := by
    simp only [fold, List.append_assoc, execute_append, p3, p2, p1, p0, initial]
    rfl
  dsimp only
  rw [seq]
  change (resultWords p3, p3.reg 29#5) = ((⟨w0.1, w1.1, w2.1, w3.1⟩ : Words), flagValue w3.2) ∧ _
  refine ⟨?_, ⟨keep3.1.trans (keep2.1.trans (keep1.1.trans (keep0.1.trans keptMask.1))), ?_⟩⟩
  · simp only [resultWords, eq0, eq1, eq2, v3.1, v3.2]
  · intro r outside
    have exclude : ∀ d ∈ [13#5, 14#5, 15#5, 16#5], r ∉ [d, 29] := by
      intro d hd h
      apply outside
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hd ⊢
      rcases hd with rfl | rfl | rfl | rfl <;> rcases h with rfl | rfl <;> simp
    exact (keep3.2 r (exclude 16 (by decide))).trans ((keep2.2 r (exclude 15 (by decide))).trans
      ((keep1.2 r (exclude 14 (by decide))).trans ((keep0.2 r (exclude 13 (by decide))).trans
        (keptMask.2 r (fun h => by
          have atCarry : r = 29#5 := by simpa using h
          subst r
          exact outside (by decide))))))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem final_fold_effect (s : CPU) (carry : Bool) (encoded : s.reg 29#5 = flagValue carry) :
    resultWords (execute finalFold s) = (addCarry38 (resultWords s, carry)).1 ∧
      frame s (execute finalFold s) [13, 14, 15, 16, 29] := by
  have decomposition : fold = finalFold ++ [.sltu 29 16 29] := by
    simp [fold, finalFold, foldWord, List.append_assoc]
  have full := fold_effect s carry encoded
  rw [decomposition, execute_append] at full
  let part := execute finalFold s
  have regs : resultWords (execute [.sltu 29 16 29] part) = resultWords part := by
    simp [execute, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, resultWords,
      Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.advance]
  refine ⟨?_, ?_⟩
  · exact regs.symm.trans (congrArg Prod.fst full.1)
  · obtain ⟨mem, keep⟩ := full.2
    constructor
    · simpa [part, execute, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step] using mem
    · intro r outside
      have ne : r ≠ (29#5) := by intro eq; subst r; exact outside (by decide)
      have h := keep r outside
      change (execute [.sltu 29 16 29] part).reg r = s.reg r at h
      have unchanged : (execute [.sltu 29 16 29] part).reg r = part.reg r := by
        by_cases zero : r = 0#5
        · subst r
          exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
        · simp [execute, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
            Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, ne, zero]
      exact unchanged.symm.trans h


end Crypto.Ed25519.Add.RISCV64
