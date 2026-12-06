import Proofs.BlsFp2Inverse.RISCVSitePublic

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp2Inverse.ARM64 (MemoryRun valueAt)
open Crypto.BlsFpNeg (modulus)

def bodyBound : Nat := (sites.map siteBound).sum

structure BodyResult {base : Addr} (c : Invocation base) (start out : CPU) : Prop where
  pointers : Pointers c.cpu out
  context : Context c out
  pc : out.pc = base + 86#64
  kept : Kept start out
  memory : MemoryRun (layout c.cpu) (nestedFrame c.cpu) start.mem sites out.mem

theorem body_pair {base : Addr} {c d : Invocation base} {s t : CPU}
    (same : Public c.cpu d.cpu)
    (readyS : Ready c .squareReal s) (readyT : Ready d .squareReal t)
    (xS : valueAt (layout c.cpu) s.mem (.input 0) < modulus)
    (yS : valueAt (layout c.cpu) s.mem (.input 48) < modulus)
    (xT : valueAt (layout d.cpu) t.mem (.input 0) < modulus)
    (yT : valueAt (layout d.cpu) t.mem (.input 48) < modulus) :
    ∃ outS outT trace, trace.length ≤ bodyBound ∧
      Native c s trace outS ∧
      Native d t trace outT ∧
      BodyResult c s outS ∧ BodyResult d t outT := by
  obtain ⟨s1, t1, ea, ca, aS, aT, arS, arT⟩ :=
    paired_mul (site := .squareReal) rfl same readyS readyT xS xT
  have yS1 := (arS.values.others (.input 48) (by decide)).symm ▸ yS
  have yT1 := (arT.values.others (.input 48) (by decide)).symm ▸ yT
  obtain ⟨s2, t2, eb, cb, bS, bT, brS, brT⟩ :=
    paired_mul (site := .squareImag) rfl same (arS.next _ rfl) (arT.next _ rfl) yS1 yT1
  have vS := (brS.values.others (.temporary 0) (by decide)).symm ▸ arS.canonical
  have vT := (brT.values.others (.temporary 0) (by decide)).symm ▸ arT.canonical
  obtain ⟨s3, t3, ec, cc, cS, cT, crS, crT⟩ :=
    paired_add same (brS.next _ rfl) (brT.next _ rfl) vS brS.canonical vT brT.canonical
  obtain ⟨s4, t4, ei, ci, iS, iT, irS, irT⟩ :=
    paired_inv same (crS.next _ rfl) (crT.next _ rfl) crS.canonical crT.canonical
  obtain ⟨s5, t5, er, cer, rS, rT, rrS, rrT⟩ :=
    paired_mul (site := .real) rfl same (irS.next _ rfl) (irT.next _ rfl) irS.canonical irT.canonical
  have invS := (rrS.values.others (.temporary 0) (by decide)).symm ▸ irS.canonical
  have invT := (rrT.values.others (.temporary 0) (by decide)).symm ▸ irT.canonical
  obtain ⟨s6, t6, em, cm, mS, mT, mrS, mrT⟩ :=
    paired_mul (site := .imagMagnitude) rfl same (rrS.next _ rfl) (rrT.next _ rfl) invS invT
  obtain ⟨s7, t7, en, cn, nS, nT, nrS, nrT⟩ :=
    paired_neg same (mrS.next _ rfl) (mrT.next _ rfl) mrS.canonical mrT.canonical
  have bound : (ea ++ (eb ++ (ec ++ (ei ++ (er ++ (em ++ en)))))).length ≤ bodyBound := by
    simp only [List.length_append, bodyBound, sites, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  refine ⟨s7, t7, _, bound, aS.append (bS.append (cS.append (iS.append (rS.append (mS.append nS))))),
    aT.append (bT.append (cT.append (iT.append (rT.append (mT.append nT))))), ?_, ?_⟩
  · exact ⟨nrS.pointers, nrS.context, nrS.pc,
      arS.kept.trans (brS.kept.trans (crS.kept.trans (irS.kept.trans (rrS.kept.trans (mrS.kept.trans nrS.kept))))),
      .cons arS.memory (.cons brS.memory (.cons crS.memory (.cons irS.memory
        (.cons rrS.memory (.cons mrS.memory (.cons nrS.memory (.done _)))))))⟩
  · exact ⟨nrT.pointers, nrT.context, nrT.pc,
      arT.kept.trans (brT.kept.trans (crT.kept.trans (irT.kept.trans (rrT.kept.trans (mrT.kept.trans nrT.kept))))),
      .cons arT.memory (.cons brT.memory (.cons crT.memory (.cons irT.memory
        (.cons rrT.memory (.cons mrT.memory (.cons nrT.memory (.done _)))))))⟩

end Crypto.BlsFp2Inverse.RISCV64
