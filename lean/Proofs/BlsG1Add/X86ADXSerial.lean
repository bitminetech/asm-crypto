import Proofs.BlsG1Add.X86ADXResultCopy

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5800000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointRegion pointValue)

structure Transcript {base : Val} (c : Invocation base) (t : Cpu) (events : List Event) : Prop where
  parts : ∃ (s prior : Cpu) (early : List Event),
    Front c s ∧ FrontTranscript c s early ∧
    Ready c s (readyLoop s) ∧ SelectorResult c s prior ∧
    prior = selectorOut s ∧ ResultCopyReady c prior ∧ ResultCopyDone c prior (resultCopied prior) ∧
    t = execute release (resultCopied prior) ∧
    events = early ++ selectorTrace s ++ wrapperEvents resultCopy prior ++ wrapperEvents release (resultCopied prior)

structure SerialResult {base : Val} (c : Invocation base) (t : Cpu) : Prop where
  answer : pointValue (byteView t.mem) (layout c.cpu).destination = reference (firstPoint c.cpu) (secondPoint c.cpu)
  pc : t.rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  sp : t.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)
  live : t.ms = none
  status : t.regs.get .rax = 0#64
  frame : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    t.mem.read p = c.cpu.mem.read p

theorem serial {base : Val} (c : Invocation base) :
    ∃ t events, LinkedReplay (family base) c.authority c.cpu events t ∧ Transcript c t events ∧ SerialResult c t := by
  obtain ⟨s,events,head,front,early⟩ := run_front c
  obtain ⟨sel,ready,selected⟩ := run_selector c front
  let t := selectorOut s
  change SelectorResult c s t at selected
  have readyCopy : ResultCopyReady c t := ⟨selected.pc,selected.stack,selected.output,selected.live,
    ⟨fun img => (head.append sel).keeps_code (c.codeRights img) (c.code img)⟩⟩
  obtain ⟨copied,copyDone⟩ := copy_result_path c readyCopy
  have walk := (head.append sel).append copied
  have insideResult (p : Val) (hit : (pointRegion ((layout c.cpu).work+576#64)).Contains p) :
      (workRegion (layout c.cpu)).Contains p :=
    Crypto.BlsFp12Conjugate.slice_inside _ 576 144 (layout_valid c).work (by change _ ≤ 720; decide) (by decide) p hit
  have link : (resultCopied t).mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base := by
    apply Crypto.BlsFp12CyclotomicPow.X86_64.read64_agree
    intro i
    have h := Crypto.ARM64.Imported.caller_region_contains_offset _ c.linkValid i.val i.isLt
    have outside := fun x => c.stackLink _ ⟨x,h⟩
    exact (copyDone.frame _ (fun x => c.outLink _ ⟨x,h⟩)).trans
      ((selected.frame _ (fun x => outside (work_inside c _ (insideResult _ x))) (fun x => outside (infinity_inside c _ x))
        (fun x => outside (spill_inside c _ (selector_saved_inside c front.ready _ x)))).trans
        (front.exterior _ outside))
  have saved (p : Val) (h : (savedArea c.cpu).Contains p) :
      (resultCopied t).mem.read p = (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).read p := by
    apply (copyDone.frame p (fun out => c.stackOutput p ⟨saved_inside c p h,out⟩)).trans
    exact (selected.frame p (fun out => saved_work c p ⟨insideResult p out,h⟩)
      (fun w => saved_work c p ⟨Crypto.BlsFp12Conjugate.slice_inside _ 0 144 (layout_valid c).work
        (by change 144 ≤ 720; decide) (by decide) _ (infinity_slice _ ▸ w),h⟩)
      (fun keep => saved_spill c p ⟨selector_saved_inside c front.ready p keep,h⟩)).trans (front.saved p h)
  obtain ⟨_,tail,returned,status,rfl⟩ := wrapper_release c copyDone.pc
    (⟨fun img => walk.keeps_code (c.codeRights img) (c.code img)⟩) ⟨copyDone.stack.trans selected.stack,copyDone.live,link,saved⟩
  refine ⟨_,_,walk.append tail,⟨s,t,events,front,early,ready,selected,rfl,readyCopy,copyDone,rfl,rfl⟩,
    ⟨?_,returned.pc,returned.stack,returned.saved,returned.live,status,?_⟩⟩
  · rw [returned.memory,copyDone.point]
    exact selector_value c front ready selected
  · intro p away result
    rw [returned.memory,copyDone.frame p result]
    exact (selected.frame p (fun h => away (work_inside c p (insideResult p h))) (fun w => away (infinity_inside c p w))
      (fun saved => away (spill_inside c p (selector_saved_inside c front.ready p saved)))).trans (front.exterior p away)

end Crypto.BlsG1Add.Standard.X86_64.ADX
