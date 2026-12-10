import Proofs.BlsG1Double.X86ADXReturn

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Double.Standard.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.X86_64 (pushedMemory returnCode)
open Crypto.ARM64.Imported (caller_outside_delta)

private theorem zero_reduce (w : Words) : w.orReduce = 0 ↔ w.value = 0 := by
  have orZero (a b : BitVec 64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  simp only [Words.orReduce, orZero, and_assoc, ← BitVec.toNat_inj]
  change (w.w0.toNat = 0 ∧ w.w1.toNat = 0 ∧ w.w2.toNat = 0 ∧ w.w3.toNat = 0 ∧
    w.w4.toNat = 0 ∧ w.w5.toNat = 0) ↔ w.value = 0
  simp only [Words.value, Crypto.X25519.Add.B, Nat.reducePow]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    simp [a,b,c,d,e,f]
  · intro h
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

structure Emission {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  memory : byteView (emitted s).mem = selectMemory (byteView s.mem) (layout c.cpu).destination
    (layout c.cpu).source (computedBase (layout c.cpu)) (inputValue (layout c.cpu) (byteView s.mem) 2 == 0) 18
  sp : (emitted s).regs.get .rsp = (layout c.cpu).work
  pc : (emitted s).rip = base+BitVec.ofNat 64 releaseOffset
  live : (emitted s).ms = none

theorem emit_run {base : Val} (c : Invocation base) {s : Cpu} (atTail : AtWrapper c s zeroOffset) :
    ∃ first next,
      LinkedReplay (family base) c.authority s first (tested s) ∧ first.length = zeroTest.length ∧ first = wrapperEvents zeroTest s ∧
      LinkedReplay (family base) c.authority (tested s) next (emitted s) ∧ next.length = select.length ∧ next = wrapperEvents select (tested s) ∧
      Emission c s := by
  obtain ⟨ptr,live,pc,mem⟩ := tested_effect atTail
  obtain ⟨first,head,countHead,seenHead⟩ := wrapper_replay scalar_fragments.2.1 atTail.ready.pc
    (atTail.ready.placed.images .wrapper) (c.codeRights .wrapper) (zero_grants c atTail) live
  have prep := atTail.ready.placed.after head c.codeRights
  have written : Selected (tested s) (emitted s) 18 :=
    select_all _ live (selection_slots c ptr) 18 (by decide)
  obtain ⟨next,tail,countTail,seenTail⟩ := wrapper_replay scalar_fragments.2.2.1 pc (prep.images .wrapper)
    (c.codeRights .wrapper) (output_grants c ptr live 18 (by decide)) written.live
  have flag := zero_flag s atTail.ready.live
  have z : (tested s).flags.zf = (inputValue (layout c.cpu) (byteView s.mem) 2 == 0) := by
    change _ = _ at flag
    rw [show (tested s).flags.zf = _ from flag, atTail.ready.pointers.source]
    have view (a : Val) : readLimbs s.mem a = readWords (byteView s.mem) a := by
      simp only [readLimbs,readWords,byteView_read64]
      rfl
    rw [view]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact zero_reduce _
  have sameBase : computed (tested s) = computedBase (layout c.cpu) := by
    rw [computed,ptr.workspace]; rfl
  refine ⟨first,next,head,countHead,seenHead,tail,countTail,seenTail,
    ⟨by rw [written.memory,ptr.destination,ptr.source,sameBase,mem,z],
      written.work.trans ptr.workspace, ?_, written.live⟩⟩
  rw [written.pc,pc,BitVec.add_assoc,← BitVec.ofNat_add]
  rfl

def finished (s : Cpu) := execute release (emitted s)

theorem exit_run {base : Val} (c : Invocation base) {s : Cpu} {pathEvents : List Event}
    (head : LinkedReplay (family base) c.authority c.cpu pathEvents (emitted s))
    (capturedRun : PlanExecution (layout c.cpu) stages (byteView (captured c.cpu).mem) (byteView s.mem))
    (info : Emission c s) :
    ∃ trace, LinkedReplay (family base) c.authority (emitted s) trace (finished s) ∧
      trace.length = release.length ∧ trace = wrapperEvents release (emitted s) ∧ Returned c.cpu (emitted s) (finished s) ∧ (finished s).regs.get .rax = 0#64 := by
  have link : (emitted s).mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base := by
    apply read64_agree
    intro i
    have here := Crypto.ARM64.Imported.caller_region_contains_offset _ c.linkValid i.val i.isLt
    apply head.keeps_unwritable
    intro allowed
    rcases c.scopeAuthority.write _ allowed with outside | stack
    · exact c.outLink _ ⟨outside,here⟩
    · exact c.stackLink _ ⟨stack,here⟩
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
          (inputValue (layout c.cpu) (byteView s.mem) 2 == 0)) 18 p (caller_outside_delta _ c.outputValid p noOut)
      exact copied.trans (capturedRun.outside (layout_valid c) p noSpill noWork)
    rw [← Crypto.X86_64.byteView_read (emitted s).mem p, ← Crypto.X86_64.byteView_read (pushedMemory c.cpu 6) p,
      ← (capture_effect c.cpu c.live).memory]
    exact Crypto.ARM64.Imported.read8_of_cell p stable
  obtain ⟨result,zero⟩ := return_facts c (⟨info.sp,info.live,link,saved⟩ : ReturnReady c (emitted s))
  have grants : Crypto.P256.ModAdd.X86_64.DataGrants c.authority release (emitted s) := by
    change Crypto.P256.ModAdd.X86_64.DataGrants c.authority (clearStatus :: returnCode 488#64 7) (emitted s)
    refine ⟨⟨[],rfl,by simp⟩, ?_⟩
    apply leave_grants c
    · simpa [clear_effect _ info.live] using info.live
    · simpa [clear_effect _ info.live, Regs.get_set_ne] using info.sp
  obtain ⟨trace,walk,len,seen⟩ := wrapper_replay scalar_fragments.2.2.2 info.pc
    ((Placed.mk c.code).after head c.codeRights |>.images .wrapper) (c.codeRights .wrapper)
    grants result.live
  exact ⟨trace,walk,len,seen,result,zero⟩

end Crypto.BlsG1Double.Standard.X86_64.ADX
