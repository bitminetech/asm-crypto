import Proofs.BlsFp2Inverse.X86SitePublic
import Proofs.BlsFp2Inverse.X86ParentMemory

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Inverse.ARM64 (MemoryRun valueAt)
open Crypto.BlsFpNeg (modulus)
open Crypto.ChaCha20.X86_64 (execute)

def bodyBound (fast : Bool) : Nat := (sites.map (siteBound fast)).sum

structure BodyResult {base : Val} (c : Invocation fast base) (start out : Cpu) : Prop where
  pointers : WrapperPointers c.cpu out
  context : CallContext c out
  pc : out.rip = base + 131#64
  live : out.ms = none
  words : ReturnWords c.cpu out
  memory : MemoryRun (layout c.cpu) (nestedFrame c.cpu) (byteView start.mem) sites (byteView out.mem)

theorem body_pair {base : Val} {c d : Invocation fast base} {s t : Cpu}
    (same : Public c.cpu d.cpu)
    (readyS : Ready c .squareReal s) (readyT : Ready d .squareReal t)
    (wordsS : ReturnWords c.cpu s) (wordsT : ReturnWords d.cpu t)
    (xS : valueAt (layout c.cpu) (byteView s.mem) (.input 0) < modulus)
    (yS : valueAt (layout c.cpu) (byteView s.mem) (.input 48) < modulus)
    (xT : valueAt (layout d.cpu) (byteView t.mem) (.input 0) < modulus)
    (yT : valueAt (layout d.cpu) (byteView t.mem) (.input 48) < modulus) :
    ∃ outS outT trace, trace.length ≤ bodyBound fast ∧
      LinkedReplay (family fast base) c.authority s trace outS ∧
      LinkedReplay (family fast base) d.authority t trace outT ∧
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
  have bound : (ea ++ (eb ++ (ec ++ (ei ++ (er ++ (em ++ en)))))).length ≤ bodyBound fast := by
    simp only [List.length_append, bodyBound, sites, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  refine ⟨s7, t7, _, bound, aS.append (bS.append (cS.append (iS.append (rS.append (mS.append nS))))),
    aT.append (bT.append (cT.append (iT.append (rT.append (mT.append nT))))), ?_, ?_⟩
  · exact ⟨nrS.ptrs, nrS.context, nrS.pc, nrS.live,
      transition_return_words nrS (transition_return_words mrS (transition_return_words rrS
      (transition_return_words irS (transition_return_words crS (transition_return_words brS
      (transition_return_words arS wordsS)))))),
      .cons arS.transaction (.cons brS.transaction (.cons crS.transaction (.cons irS.transaction
      (.cons rrS.transaction (.cons mrS.transaction (.cons nrS.transaction (.done _)))))))⟩
  · exact ⟨nrT.ptrs, nrT.context, nrT.pc, nrT.live,
      transition_return_words nrT (transition_return_words mrT (transition_return_words rrT
      (transition_return_words irT (transition_return_words crT (transition_return_words brT
      (transition_return_words arT wordsT)))))),
      .cons arT.transaction (.cons brT.transaction (.cons crT.transaction (.cons irT.transaction
      (.cons rrT.transaction (.cons mrT.transaction (.cons nrT.transaction (.done _)))))))⟩

end Crypto.BlsFp2Inverse.X86_64
