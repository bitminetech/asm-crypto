import Proofs.Curve25519Sub.RISCV64Serial

namespace Crypto.Curve25519Sub.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Add (Word Words mask38)
open Crypto.X25519.Add.RISCV64 (flagValue frame execute_append resultWords mask mask_effect mask_frame)
open Crypto.Poly1305.RISCV64 (execute)

private theorem sub_flag (a : Word) (b : Bool) :
    subWord a (flagValue b) false = subWord a 0 b := by
  cases b <;> simp [subWord, flagValue]

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem fold_effect (s : CPU) (carry : Bool) (encoded : s.reg 29#5 = flagValue carry) :
    let out := execute fold s
    let result := subBorrow38 (resultWords s, carry)
    (resultWords out, out.reg 29#5) = (result.1, flagValue result.2) ∧
      frame s out [5, 6, 13, 14, 15, 16, 29] := by
  let initial := execute mask s
  let p0 := execute (foldWord 13#5 29#5 5#5) initial
  let p1 := execute (foldWord 14#5 5#5 6#5) p0
  let p2 := execute (foldWord 15#5 6#5 5#5) p1
  let p3 := execute (foldWord 16#5 5#5 29#5) p2
  let w0 := subWord (s.reg 13#5) (mask38 carry) false
  let w1 := subWord (s.reg 14#5) 0 w0.2
  let w2 := subWord (s.reg 15#5) 0 w1.2
  let w3 := subWord (s.reg 16#5) 0 w2.2
  have keptMask := mask_frame s
  have maskSet := mask_effect s carry encoded
  have keep0 := foldWord_frame initial 13 29 5
  have keep1 := foldWord_frame p0 14 5 6
  have keep2 := foldWord_frame p1 15 6 5
  have keep3 := foldWord_frame p2 16 5 29
  have v0 : p0.reg 13#5 = w0.1 ∧ p0.reg 5#5 = flagValue w0.2 := by
    have h := fold_word initial 13 29 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have source : initial.reg 13#5 = s.reg 13#5 := keptMask.2 _ (by decide)
    change initial.reg 29#5 = mask38 carry at maskSet
    change (p0.reg 13#5, p0.reg 5#5) =
      ((subWord (initial.reg 13#5) (initial.reg 29#5) false).1,
        flagValue (subWord (initial.reg 13#5) (initial.reg 29#5) false).2) at h
    rw [source, maskSet] at h
    simpa only [Prod.mk.injEq] using h
  have v1 : p1.reg 14#5 = w1.1 ∧ p1.reg 6#5 = flagValue w1.2 := by
    have h := fold_word p0 14 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have source : p0.reg 14#5 = s.reg 14#5 :=
      (keep0.2 _ (by decide)).trans (keptMask.2 _ (by decide))
    change (p1.reg 14#5, p1.reg 6#5) =
      ((subWord (p0.reg 14#5) (p0.reg 5#5) false).1,
        flagValue (subWord (p0.reg 14#5) (p0.reg 5#5) false).2) at h
    rw [source, v0.2, sub_flag] at h
    simpa only [Prod.mk.injEq] using h
  have v2 : p2.reg 15#5 = w2.1 ∧ p2.reg 5#5 = flagValue w2.2 := by
    have h := fold_word p1 15 6 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have source : p1.reg 15#5 = s.reg 15#5 :=
      (keep1.2 _ (by decide)).trans ((keep0.2 _ (by decide)).trans (keptMask.2 _ (by decide)))
    change (p2.reg 15#5, p2.reg 5#5) =
      ((subWord (p1.reg 15#5) (p1.reg 6#5) false).1,
        flagValue (subWord (p1.reg 15#5) (p1.reg 6#5) false).2) at h
    rw [source, v1.2, sub_flag] at h
    simpa only [Prod.mk.injEq] using h
  have v3 : p3.reg 16#5 = w3.1 ∧ p3.reg 29#5 = flagValue w3.2 := by
    have h := fold_word p2 16 5 29 (by decide) (by decide) (by decide) (by decide) (by decide)
    have source : p2.reg 16#5 = s.reg 16#5 :=
      (keep2.2 _ (by decide)).trans ((keep1.2 _ (by decide)).trans
        ((keep0.2 _ (by decide)).trans (keptMask.2 _ (by decide))))
    change (p3.reg 16#5, p3.reg 29#5) =
      ((subWord (p2.reg 16#5) (p2.reg 5#5) false).1,
        flagValue (subWord (p2.reg 16#5) (p2.reg 5#5) false).2) at h
    rw [source, v2.2, sub_flag] at h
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
    have h0 : r ∉ [13#5, 5#5] := by
      intro hit; rcases List.mem_cons.mp hit with rfl | hit
      · exact outside (by decide)
      · obtain rfl := List.mem_singleton.mp hit
        exact outside (by decide)
    have h1 : r ∉ [14#5, 6#5] := by
      intro hit; rcases List.mem_cons.mp hit with rfl | hit
      · exact outside (by decide)
      · obtain rfl := List.mem_singleton.mp hit
        exact outside (by decide)
    have h2 : r ∉ [15#5, 5#5] := by
      intro hit; rcases List.mem_cons.mp hit with rfl | hit
      · exact outside (by decide)
      · obtain rfl := List.mem_singleton.mp hit
        exact outside (by decide)
    have h3 : r ∉ [16#5, 29#5] := by
      intro hit; rcases List.mem_cons.mp hit with rfl | hit
      · exact outside (by decide)
      · obtain rfl := List.mem_singleton.mp hit
        exact outside (by decide)
    exact (keep3.2 r h3).trans ((keep2.2 r h2).trans ((keep1.2 r h1).trans
      ((keep0.2 r h0).trans (keptMask.2 r (fun hit => by
        obtain rfl := List.mem_singleton.mp hit
        exact outside (by decide))))))

end Crypto.Curve25519Sub.RISCV64
