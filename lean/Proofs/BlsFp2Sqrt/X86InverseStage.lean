import Proofs.BlsFp2Sqrt.X86Orient
import Proofs.BlsFp2Sqrt.X86InversePair

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsFpNeg (modulus)

structure InverseUpdated {base : Val} (c : Invocation base) (s out : Cpu) : Prop where
  next : AtCall c 11 out
  numerical : workspace c.cpu out 0 = fromFp ((toFp (workspace c.cpu s 1)).inverse)
  firstFlag : out.regs.get .r12 = s.regs.get .r12
  secondFlag : out.regs.get .r13 = s.regs.get .r13
  frame : ∀ p, ¬(childFrame c.cpu).Contains p → ¬(slot c.cpu 0).Contains p → out.mem.read p = s.mem.read p

set_option maxRecDepth 18000 in
theorem run_inverse {base : Val} {c d : Invocation base} (pub : SamePublic c d) {s t : Cpu}
    (a : AtCall c 10 s) (b : AtCall d 10 t) (u : workspace c.cpu s 1 < modulus) (v : workspace d.cpu t 1 < modulus) :
    ∃ x y events, events.length ≤ 501000 ∧ LinkedReplay (family base) c.authority s events x ∧ LinkedReplay (family base) d.authority t events y ∧
      InverseUpdated c s x ∧ InverseUpdated d t y := by
  obtain ⟨headS,ctxS,regsS⟩ := invoke_run a
  obtain ⟨headT,ctxT,regsT⟩ := invoke_run b
  have safeS : workspace c.cpu (entered 10 s) 1 < modulus := (power_input_same regsS).symm ▸ u
  have safeT : workspace d.cpu (entered 10 t) 1 < modulus := (power_input_same regsT).symm ▸ v
  obtain ⟨x,y,trace,child,pathS,pathT,valS,valT⟩ := inverse_pair pub regsS regsT ctxS ctxT safeS safeT
  have same := call_trace_public pub 10 a.live b.live a.pc b.pc a.pointers b.pointers
  rw [← same] at headT
  have finish {k : Invocation base} {before after : Cpu} (regs : Entered k 10 before (entered 10 before))
      (value : InverseResult k (entered 10 before) after) (ctx : Context k after) : InverseUpdated k before after := by
    have numeric : workspace k.cpu after 0 = fromFp ((toFp (workspace k.cpu (entered 10 before) 1)).inverse) := value.value
    rw [power_input_same regs] at numeric
    have pointers : Pointers k after := ⟨value.stack,(value.saved 1).trans regs.input,
      (value.saved 0).trans regs.output,(value.saved 4).trans regs.exponent⟩
    refine ⟨⟨value.returns,value.live,pointers,ctx⟩,numeric,
      (value.saved 2).trans regs.firstFlag,(value.saved 3).trans regs.secondFlag,?_⟩
    intro p child out
    have step := value.outside p (fun h => child (child_part k 8 1000 (by decide) p h)) out
    have next := entry_cells regs p (fun h => child (child_part k 1008 8 (by decide) p h))
    have previous : (entered 10 before).mem.read p = before.mem.read p := by
      rw [← byteView_read (entered 10 before).mem p,← byteView_read before.mem p]
      exact read8_of_cell p next
    exact step.trans previous
  have small : (callTrace 10 s ++ trace).length ≤ 501000 := by
    rw [List.length_append]
    have lead := call_trace_bound 10 s
    change trace.length ≤ 500025 at child
    omega
  exact ⟨x,y,_, small,headS.append pathS,headT.append pathT,finish regsS valS (ctxS.advance pathS),
    finish regsT valT (ctxT.advance pathT)⟩

theorem InverseUpdated.input {base : Val} {c : Invocation base} {s t : Cpu}
    (ready : InverseUpdated c s t) (before : BodyMemory c s) : BodyMemory c t :=
  ⟨fun p h => (ready.frame p
    (fun w => c.stackInput p ⟨Crypto.HMACSHA256.regionSlice_inside _ _ _ (frame_valid c)
      (by change 0+1016 ≤ 1264; decide) p w,h⟩)
    (fun w => c.stackInput p ⟨slot_inside c 0 p w,h⟩)).trans (before.input p h),
    fun p f g => (ready.frame p f (g 0)).trans (before.frame p f g)⟩

theorem InverseUpdated.saved {base : Val} {c : Invocation base} {s t : Cpu}
    (ready : InverseUpdated c s t) (j : Fin 4) (other : (0 : Fin 4) ≠ j) :
    workspace c.cpu t j = workspace c.cpu s j :=
  keep_workspace j (fun p h => ready.frame p (fun w =>
    Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 0+1016 ≤ 1016 + 48 * Fin.val j; omega)
      (by have := j.isLt; change 1016 + 48 * Fin.val j+48 ≤ 1264; omega) p ⟨w,h⟩)
    (fun w => distinct_slots c other p ⟨w,h⟩))

end Crypto.BlsFp2Sqrt.X86_64
