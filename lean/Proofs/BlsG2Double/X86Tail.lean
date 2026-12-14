import Proofs.BlsG2Double.X86Return
import Proofs.BlsG2Double.ZeroWords

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Double.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.BlsG1Double (selectMemory)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.X86_64 (byteView byteView_read64 Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFpPow.X86_64.Standard (zeroStatus cleared clear_effect)
open Crypto.ARM64.Imported (caller_outside_delta)

structure Emission {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  memory : byteView (emitted s).mem = selectMemory (byteView s.mem) (layout c.cpu).destination
    (layout c.cpu).source (computedBase (layout c.cpu)) (zeroPair (inputValue (layout c.cpu) (byteView s.mem) 2)) 36
  sp : (emitted s).regs.get .rsp = (layout c.cpu).work
  pc : (emitted s).rip = base+BitVec.ofNat 64 releaseOffset
  live : (emitted s).ms = none
  placed : Placed c.cpu (emitted s)

theorem emit_run {base : Val} (c : Invocation base) {s : Cpu} (atTail : AtWrapper c s zeroOffset) :
    ∃ first next,
      LinkedReplay (family base) c.authority s first (tested s) ∧ first.length = zeroTest.length ∧ first = wrapperEvents zeroTest s ∧
      LinkedReplay (family base) c.authority (tested s) next (emitted s) ∧ next.length = select.length ∧ next = wrapperEvents select (tested s) ∧
      Emission c s := by
  obtain ⟨ptr,live,pc,mem⟩ := tested_effect atTail
  have code : Crypto.X86_64.Linked.CodeAuthority wrapperBytes base c.authority := by
    simpa only [Image.addr, c.pc] using c.codeRights .wrapper
  have loaded {t : Cpu} (mapped : Placed c.cpu t) : Crypto.X86_64.FieldReplay.loaded wrapperBytes base t := by
    simpa only [Image.addr, c.pc] using mapped.images .wrapper
  obtain ⟨first,head,countHead,seenHead⟩ := wrapper_replay scalar_fragments.2.1 atTail.ready.pc
    (loaded atTail.ready.placed) code (zero_grants c atTail) live
  have prep := atTail.ready.placed.after (by rw [c.pc]; exact head) c.codeRights
  have written : Selected (tested s) (emitted s) 36 :=
    select_all _ live (selection_slots c ptr) 36 (by decide)
  obtain ⟨next,tail,countTail,seenTail⟩ := wrapper_replay scalar_fragments.2.2.1 pc (loaded prep)
    code (output_grants c ptr live 36 (by decide)) written.live
  have flag := zero_flag s atTail.ready.live
  have z : (tested s).flags.zf = zeroPair (inputValue (layout c.cpu) (byteView s.mem) 2) := by
    change _ = _ at flag
    rw [show (tested s).flags.zf = _ from flag, atTail.ready.pointers.source]
    have view (a : Val) : readLimbs s.mem a = readWords (byteView s.mem) a := by
      simp only [readLimbs, readWords, byteView_read64]
      rfl
    rw [view, view]
    change _ = zeroPair (readFp2 (byteView s.mem) ((layout c.cpu).source + 192#64)).values
    rw [show (240#64 : Val) = 192#64 + 48#64 from rfl, ← BitVec.add_assoc]
    exact zero_components _ _
  have sameBase : computed (tested s) = computedBase (layout c.cpu) := by
    rw [computed,ptr.workspace]; rfl
  refine ⟨first,next,head,countHead,seenHead,tail,countTail,seenTail,
    ⟨by rw [written.memory,ptr.destination,ptr.source,sameBase,mem,z],
      written.work.trans ptr.workspace, ?_, written.live, prep.after (by rw [c.pc]; exact tail) c.codeRights⟩⟩
  rw [written.pc,pc,BitVec.add_assoc,← BitVec.ofNat_add]
  rfl

def finished (s : Cpu) := execute release (emitted s)

theorem emission_outside {base : Val} (c : Invocation base) {s : Cpu}
    (arithmetic : PlanExecution (layout c.cpu) stages (byteView (captured c.cpu).mem) (byteView s.mem))
    (info : Emission c s) (p : Val) (stack : ¬(stackRegion c.cpu).Contains p)
    (output : ¬(pointRegion (layout c.cpu).destination).Contains p) :
    (emitted s).mem.read p = c.cpu.mem.read p := by
  rw [← Crypto.X86_64.byteView_read (emitted s).mem p, ← Crypto.X86_64.byteView_read c.cpu.mem p]
  apply Crypto.ARM64.Imported.read8_of_cell
  rw [info.memory, selectMemory]
  have store := writeWords_outside (byteView s.mem) (layout c.cpu).destination
    (BlsG1Double.selectWord (byteView s.mem) (layout c.cpu).source (computedBase (layout c.cpu))
      (zeroPair (inputValue (layout c.cpu) (byteView s.mem) 2))) 36 p
    (caller_outside_delta _ c.outputValid p output)
  have noSpill : ¬(layout c.cpu).spill.Contains p := fun h => stack (spill_inside c p h)
  have noWork : ¬(workRegion (layout c.cpu)).Contains p := fun h => stack (work_inside c p h)
  refine store.trans ((arithmetic.outside (layout_valid c) p noSpill noWork).trans ?_)
  have same := capture_outside c p (fun h => stack (saved_inside c p h))
  simp only [byteView, Arm64.Memory.ofFn, same]

theorem exit_run {base : Val} (c : Invocation base) {s : Cpu}
    (capturedRun : PlanExecution (layout c.cpu) stages (byteView (captured c.cpu).mem) (byteView s.mem))
    (info : Emission c s) :
    ∃ trace, LinkedReplay (family base) c.authority (emitted s) trace (finished s) ∧
      trace.length = release.length ∧ trace = wrapperEvents release (emitted s) ∧ Returned c.cpu (emitted s) (finished s) := by
  have link : (emitted s).mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base := by
    apply Crypto.BlsFp12CyclotomicPow.X86_64.read64_agree
    intro i
    have here := Crypto.ARM64.Imported.caller_region_contains_offset _ c.linkValid i.val i.isLt
    exact emission_outside c capturedRun info _ (fun h => c.stackLink _ ⟨h, here⟩)
      (fun h => c.outLink _ ⟨h, here⟩)
  have saved (p : Val) (here : (savedArea c.cpu).Contains p) :
      (emitted s).mem.read p = (pushedMemory c.cpu 6).read p := by
    have noOut : ¬(pointRegion (layout c.cpu).destination).Contains p :=
      fun h => c.stackOutput p ⟨saved_inside c p here,h⟩
    have noSpill := fun h => saved_spill c p ⟨h,here⟩
    have noWork := fun h => saved_work c p ⟨h,here⟩
    have stable : (byteView (emitted s).mem).cells p = (byteView (captured c.cpu).mem).cells p := by
      rw [info.memory,selectMemory]
      have copied := writeWords_outside (byteView s.mem) (layout c.cpu).destination
        (BlsG1Double.selectWord (byteView s.mem) (layout c.cpu).source (computedBase (layout c.cpu))
          (zeroPair (inputValue (layout c.cpu) (byteView s.mem) 2))) 36 p (caller_outside_delta _ c.outputValid p noOut)
      exact copied.trans (capturedRun.outside (layout_valid c) p noSpill noWork)
    rw [← Crypto.X86_64.byteView_read (emitted s).mem p, ← Crypto.X86_64.byteView_read (pushedMemory c.cpu 6) p,
      ← (capture_effect c.cpu c.live).memory]
    exact Crypto.ARM64.Imported.read8_of_cell p stable
  have result := return_facts c (⟨info.sp,info.live,link,saved⟩ : ReturnReady c (emitted s))
  have grants : Crypto.P256.ModAdd.X86_64.DataGrants c.authority release (emitted s) := by
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    change Crypto.P256.ModAdd.X86_64.DataGrants c.authority (Crypto.HMACSHA256.X86_64.returnCode 488#64 7)
      (step zeroStatus (emitted s))
    rw [clear_effect _ info.live]
    apply leave_grants c (q := cleared (emitted s)) (show (cleared (emitted s)).ms = none from info.live)
    simpa only [cleared, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)] using info.sp
  obtain ⟨trace,walk,len,seen⟩ := wrapper_replay scalar_fragments.2.2.2 info.pc
    (by simpa only [Image.addr, c.pc] using info.placed.images .wrapper)
    (by simpa only [Image.addr, c.pc] using c.codeRights .wrapper)
    grants result.live
  exact ⟨trace,walk,len,seen,result⟩

end Crypto.BlsG2Double.X86_64
