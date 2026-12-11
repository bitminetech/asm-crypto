import Proofs.X25519MulStandard.RISCV64ScaleWord

namespace Crypto.X25519.Mul.Standard.RISCV64


open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.RISCV64 (frame execute_append resultWords memoryWords)

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem scale_effect (s : CPU) :
    let out := execute scale s
    (resultWords out, out.reg 28#5) = scale38Limbs (memoryWords s (s.reg 2#5 + 32)) ∧
      out.reg 17#5 = 38#64 ∧ frame s out [5, 6, 13, 14, 15, 16, 17, 28] := by
  let p0 := execute scaleFirst s
  let p1 := execute (scaleColumn 14 40) p0
  let p2 := execute (scaleColumn 15 48) p1
  let p3 := execute (scaleColumn 16 56) p2
  let a := memoryWords s (s.reg 2#5 + 32)
  let w0 := scale38Word a.low 0
  let w1 := scale38Word a.midLow w0.2
  let w2 := scale38Word a.midHigh w1.2
  let w3 := scale38Word a.high w2.2
  obtain ⟨first, c0, keep0⟩ := first_column s
  have eq0 : p0.reg 13#5 = w0.1 ∧ p0.reg 28#5 = w0.2 :=
    ⟨congrArg Prod.fst first, congrArg Prod.snd first⟩
  have keep1 := scale_column_frame p0 14 40
  have keep2 := scale_column_frame p1 15 48
  have keep3 := scale_column_frame p2 16 56
  have c1 : p1.reg 17#5 = 38#64 := (keep1.2 _ (by decide)).trans c0
  have c2 : p2.reg 17#5 = 38#64 := (keep2.2 _ (by decide)).trans c1
  have src0 : p0.reg 2#5 = s.reg 2#5 := keep0.2 _ (by decide)
  have src1 : p1.reg 2#5 = s.reg 2#5 := (keep1.2 _ (by decide)).trans src0
  have src2 : p2.reg 2#5 = s.reg 2#5 := (keep2.2 _ (by decide)).trans src1
  have mem0 : p0.mem = s.mem := keep0.1
  have mem1 : p1.mem = s.mem := keep1.1.trans mem0
  have mem2 : p2.mem = s.mem := keep2.1.trans mem1
  have r1 : p0.mem.read64 (p0.reg 2#5 + 40) = a.midLow := by rw [mem0, src0]; simp [a, memoryWords, BitVec.add_assoc]
  have r2 : p1.mem.read64 (p1.reg 2#5 + 48) = a.midHigh := by rw [mem1, src1]; simp [a, memoryWords, BitVec.add_assoc]
  have r3 : p2.mem.read64 (p2.reg 2#5 + 56) = a.high := by rw [mem2, src2]; simp [a, memoryWords, BitVec.add_assoc]
  have eq1 : p1.reg 14#5 = w1.1 ∧ p1.reg 28#5 = w1.2 := by
    have h := scale_column_effect p0 14 40 (by decide) c0
    rw [r1, eq0.2] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have eq2 : p2.reg 15#5 = w2.1 ∧ p2.reg 28#5 = w2.2 := by
    have h := scale_column_effect p1 15 48 (by decide) c1
    rw [r2, eq1.2] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have eq3 : p3.reg 16#5 = w3.1 ∧ p3.reg 28#5 = w3.2 := by
    have h := scale_column_effect p2 16 56 (by decide) c2
    rw [r3, eq2.2] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have v0 : p3.reg 13#5 = w0.1 :=
    (keep3.2 _ (by decide)).trans ((keep2.2 _ (by decide)).trans ((keep1.2 _ (by decide)).trans eq0.1))
  have v1 : p3.reg 14#5 = w1.1 :=
    (keep3.2 _ (by decide)).trans ((keep2.2 _ (by decide)).trans eq1.1)
  have v2 : p3.reg 15#5 = w2.1 := (keep3.2 _ (by decide)).trans eq2.1
  have seq : execute scale s = p3 := by
    rw [show scale = scaleFirst ++ scaleColumn 14 40 ++ scaleColumn 15 48 ++ scaleColumn 16 56 from rfl]
    simp only [List.append_assoc, execute_append, p3, p2, p1, p0]
  dsimp only
  rw [seq]
  change (resultWords p3, p3.reg 28#5) = ((⟨w0.1, w1.1, w2.1, w3.1⟩ : Words), w3.2) ∧ _
  refine ⟨?_, (keep3.2 17 (by decide)).trans c2, keep3.1.trans mem2, ?_⟩
  · simp only [resultWords, v0, v1, v2, eq3.1, eq3.2]
  · intro r untouched
    have exclude (d : Reg) (hd : d ∈ [14#5, 15#5, 16#5]) : r ∉ [d, 5, 6, 28] := by
      intro hit
      apply untouched
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit hd ⊢
      rcases hd with rfl | rfl | rfl <;> rcases hit with rfl | rfl | rfl | rfl <;> simp
    have start : r ∉ [5#5, 13#5, 17#5, 28#5] := by
      intro hit
      apply untouched
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit ⊢
      rcases hit with rfl | rfl | rfl | rfl <;> simp
    exact (keep3.2 r (exclude 16 (by decide))).trans ((keep2.2 r (exclude 15 (by decide))).trans
      ((keep1.2 r (exclude 14 (by decide))).trans (keep0.2 r start)))

end Crypto.X25519.Mul.Standard.RISCV64
