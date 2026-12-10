import Proofs.BlsG1Add.X86ADXSelectorEntry
import Proofs.BlsG1Double.X86Return

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 5100000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.ARM64.Imported (caller_region_contains_offset DataAccess)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction pop_step restoreSlot releaseFrame release_step
  restoredState restored_stack_and_link restored_live restored_register pushedMemory savedBase savedOffset frame_saved_word
  frame_saved_memory)
open Crypto.Poly1305.X86_64 (caller_leave_execution)

abbrev ReadByte (a : Authority) (p : Val) := canonical p = true ∧ a.readable p

private theorem return_word {a : Authority} {p : Val}
    (bytes : ∀ j < 8, ReadByte a (p+BitVec.ofNat 64 j)) :
    ∀ q ∈ ([⟨false,p,8⟩] : List DataAccess), ∀ z, DataByte q z →
      canonical z = true ∧ (if q.write then a.writable z else a.readable z) := by
  intro q mem z hit
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨j,range,rfl⟩ := hit
  exact bytes _ range

private theorem pop_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (bytes : ∀ i < 8 * (slots.length+1), ReadByte a (s.regs.get .rsp+BitVec.ofNat 64 i)) :
    DataGrants a (slots.map popInstruction ++ [⟨.ret,1⟩]) s := by
  induction slots generalizing s with
  | nil =>
    exact ⟨⟨_,rfl,return_word (fun i hi => bytes i (by simpa using hi))⟩,trivial⟩
  | cons slot rest ih =>
    simp only [List.map_cons,List.cons_append,DataGrants]
    refine ⟨⟨_,rfl,return_word (fun i hi => bytes i (by simp; omega))⟩,?_⟩
    rw [pop_step _ _ live]
    apply ih (restoreSlot s slot) (by exact live) (fun q h => saved q (List.mem_cons_of_mem _ h))
    intro i hi
    have sp : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp+8#64 := by
      rw [restoreSlot,Regs.get_set_ne _ _ _ _ (saved slot List.mem_cons_self),Regs.get_set_same]
    rw [sp,BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
    exact bytes _ (by simp; omega)

theorem release_grants (a : Authority) (s : Cpu) (bytes : Val) (len : Nat) (live : s.ms = none)
    (read : ∀ i < 56, ReadByte a (s.regs.get .rsp+bytes+BitVec.ofNat 64 i)) :
    DataGrants a (returnCode bytes len) s := by
  unfold returnCode
  refine ⟨⟨[],rfl,by simp⟩,?_⟩
  rw [release_step _ _ _ live]
  apply pop_grants _ _ _ (by exact live) (by decide +kernel)
  intro i hi
  rw [releaseFrame,Regs.get_set_same]
  exact read i hi

def selectorRelease := [setImmediate .rax 0#64 5] ++ returnCode 8#64 4

theorem selector_release_code : checkSelector 623 selectorRelease = true := by decide +kernel

structure SelectorExit {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = resume base 806
  stack : t.regs.get .rsp = (layout c.cpu).work
  output : t.regs.get .r12 = (layout c.cpu).destination
  status : t.regs.get .rax = 0#64
  live : t.ms = none
  memory : t.mem = s.mem

structure SelectorEnd (entry before after : Cpu) : Prop where
  pc : after.rip = entry.mem.readSize .q (entry.regs.get .rsp)
  stack : after.regs.get .rsp = entry.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, after.regs.get (savedReg i) = entry.regs.get (savedReg i)
  status : after.regs.get .rax = 0#64
  live : after.ms = none
  memory : after.mem = before.mem

theorem selector_exit_effect (entry s : Cpu) (live : s.ms = none)
    (stack : s.regs.get .rsp = entry.regs.get .rsp-56#64)
    (target : canonical (s.mem.readSize .q (entry.regs.get .rsp)) = true)
    (link : s.mem.readSize .q (entry.regs.get .rsp) = entry.mem.readSize .q (entry.regs.get .rsp))
    (valid : (selectorSaved entry).Valid)
    (saved : ∀ p, (selectorSaved entry).Contains p → s.mem.read p = (pushedMemory entry 6).read p) :
    SelectorEnd entry s (execute selectorRelease s) := by
  let t := step (setImmediate .rax 0#64 5) s
  have zeroed := set_immediate s .rax 0#64 5 live
  have sameSp : t.regs.get .rsp = s.regs.get .rsp := by
    change (step (setImmediate .rax 0#64 5) s).regs.get .rsp = _
    rw [zeroed,Regs.get_set_ne _ _ _ _ (by decide)]
  have sameMem : t.mem = s.mem := by change (step (setImmediate .rax 0#64 5) s).mem = _; rw [zeroed]
  have nextLive : t.ms = none := (congrArg Cpu.ms zeroed).trans live
  have back : t.regs.get .rsp+8#64+48#64 = entry.regs.get .rsp := by rw [sameSp,stack]; bv_omega
  have canonicalLink : canonical (t.mem.readSize .q (t.regs.get .rsp+8#64+48#64)) = true := by
    rw [back,sameMem]; exact target
  have run : execute selectorRelease s = restoredState t 8#64 4 := by
    unfold selectorRelease
    rw [Crypto.Poly1305.X86_64.execute_append]
    exact caller_leave_execution t 8#64 4 nextLive canonicalLink
  obtain ⟨sp,pc,mem⟩ := restored_stack_and_link t 8#64 4
  rw [run]
  refine ⟨?_,?_,?_,?_,(restored_live ..).trans nextLive,mem.trans sameMem⟩
  · rw [pc,back,sameMem,link]
  · rw [sp,sameSp,stack]
    bv_omega
  · intro i
    rw [restored_register]
    have addr : t.regs.get .rsp+8#64+BitVec.ofNat 64 (8*(5-i.val)) =
        (selectorSaved entry).base+BitVec.ofNat 64 (savedOffset i) := by
      rw [sameSp,stack]
      unfold selectorSaved savedBase savedOffset
      bv_omega
    rw [addr,sameMem]
    have contents : s.mem.readSize .q ((selectorSaved entry).base+BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory entry 6).readSize .q ((selectorSaved entry).base+BitVec.ofNat 64 (savedOffset i)) := by
      apply Crypto.BlsFp12CyclotomicPow.X86_64.read64_agree
      intro j
      apply saved
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ valid _ (by
        change savedOffset i+j.val < 48
        have := i.isLt
        have := j.isLt
        unfold savedOffset
        omega)
    rw [contents,selectorSaved,← frame_saved_memory .entry]
    exact frame_saved_word .entry entry i
  · rw [Crypto.HMACSHA256.X86_64.restored_status]
    change (step (setImmediate .rax 0#64 5) s).regs.get .rax = _
    rw [zeroed,Regs.get_set_same]
    rfl

theorem selector_return_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (read : ∀ i < 56, ReadByte a (s.regs.get .rsp+8#64+BitVec.ofNat 64 i)) :
    DataGrants a selectorRelease s := by
  rw [selectorRelease,data_grants_append]
  refine ⟨⟨⟨[],rfl,by simp⟩,trivial⟩,?_⟩
  change DataGrants a (returnCode 8#64 4) (step (setImmediate .rax 0#64 5) s)
  have next := set_immediate s .rax 0#64 5 live
  refine release_grants _ _ _ _ ((congrArg Cpu.ms next).trans live) ?_
  intro i hi
  rw [next,Regs.get_set_ne _ _ _ _ (by decide)]
  exact read i hi

theorem selector_release {base : Val} (c : Invocation base) {entry s : Cpu} (arrival : SelectArrival c entry)
    (placed : Placed base s)
    (pc : s.rip = Image.selector.address base+623#64)
    (stack : s.regs.get .rsp = (layout c.cpu).work-64#64) (live : s.ms = none)
    (link : s.mem.readSize .q (callSlot c.cpu).base = resume base 806)
    (saved : ∀ p, (selectorSaved entry).Contains p → s.mem.read p = (pushedMemory entry 6).read p) :
    ∃ events, LinkedReplay (family base) c.authority s events (execute selectorRelease s) ∧
      SelectorExit c s (execute selectorRelease s) ∧ events = wrapperEvents selectorRelease s := by
  have grants := selector_return_data c.authority s live
    (fun i hi => by
      have eq : s.regs.get .rsp+8#64+BitVec.ofNat 64 i = (stackRegion c.cpu).base+BitVec.ofNat 64 (552+i) := by
        rw [stack]
        simp only [layout,stackRegion,BitVec.ofNat_add]
        bv_omega
      rw [eq]
      exact c.readStack _ (caller_region_contains_offset _ c.stackValid _ (by change _ < 1384; omega)))
  have back : entry.regs.get .rsp = (callSlot c.cpu).base := by rw [arrival.stack,call_base]
  have ret := selector_exit_effect entry s live (by rw [stack,arrival.stack]; bv_omega)
    (by rw [back,link]; exact c.selectorResume) (by rw [back,link,← back,arrival.link])
    (selector_saved_valid c arrival) saved
  obtain ⟨events,native,_,trace⟩ := selector_replay selector_release_code pc (placed.images .selector)
    (c.codeRights .selector) grants ret.live
  refine ⟨events,native,⟨ret.pc.trans arrival.link,?_,?_,ret.status,ret.live,ret.memory⟩,trace⟩
  · rw [ret.stack,arrival.stack,BitVec.sub_add_cancel]
  · exact (ret.saved 2).trans arrival.output

structure ReturnReady {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = (layout c.cpu).work
  live : s.ms = none
  link : s.mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p

private theorem release_parts : release = [setImmediate .rax 0#64 5] ++ returnCode 728#64 7 := rfl

theorem wrapper_release {base : Val} (c : Invocation base) {s : Cpu} (pc : s.rip = base+1075#64)
    (placed : Placed base s) (ready : ReturnReady c s) :
    ∃ events, LinkedReplay (family base) c.authority s events (execute release s) ∧
      BlsG1Double.X86_64.Returned c.cpu s (execute release s) ∧
      (execute release s).regs.get .rax = 0#64 ∧ events = wrapperEvents release s := by
  let u := step (setImmediate .rax 0#64 5) s
  have set := set_immediate s .rax 0#64 5 ready.live
  have us : u.regs.get .rsp = (layout c.cpu).work := by
    change (step (setImmediate .rax 0#64 5) s).regs.get .rsp = _
    rw [set,Regs.get_set_ne _ _ _ _ (by decide),ready.stack]
  have same : u.mem = s.mem := by
    change (step (setImmediate .rax 0#64 5) s).mem = s.mem
    rw [set]
  have live : u.ms = none := (congrArg Cpu.ms set).trans ready.live
  have back : u.regs.get .rsp+728#64+48#64 = (linkRegion c.cpu).base := by
    rw [us]
    change c.cpu.regs.get .rsp-776#64+728#64+48#64 = c.cpu.regs.get .rsp
    bv_omega
  have target : canonical (u.mem.readSize .q (u.regs.get .rsp+728#64+48#64)) = true := by
    rw [back,same,ready.link]
    exact c.returnCanonical
  have out : execute release s = restoredState u 728#64 7 := by
    rw [release_parts,Crypto.Poly1305.X86_64.execute_append]
    exact caller_leave_execution u 728#64 7 live target
  obtain ⟨sp,atLink,mem⟩ := restored_stack_and_link u 728#64 7
  have regs : ∀ i : Fin 6, (restoredState u 728#64 7).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
    intro i
    rw [restored_register]
    have addr : u.regs.get .rsp+728#64+BitVec.ofNat 64 (8*(5-i.val)) =
        (savedArea c.cpu).base+BitVec.ofNat 64 (savedOffset i) := by
      rw [us,saved_area_base]
      unfold savedBase savedOffset layout
      bv_omega
    rw [addr,same]
    have content : s.mem.readSize .q ((savedArea c.cpu).base+BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory c.cpu 6).readSize .q ((savedArea c.cpu).base+BitVec.ofNat 64 (savedOffset i)) := by
      apply Crypto.BlsFp12CyclotomicPow.X86_64.read64_agree
      intro j
      apply ready.saved
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (saved_valid c) _ (by
        change savedOffset i+j.val < 48
        have := i.isLt
        have := j.isLt
        unfold savedOffset
        omega)
    rw [content,saved_area_base,← frame_saved_memory .entry]
    exact frame_saved_word .entry c.cpu i
  have result : BlsG1Double.X86_64.Returned c.cpu s (execute release s) := by
    rw [out]
    refine ⟨by rw [atLink,back,same,ready.link]; rfl, ?_,regs,(restored_live ..).trans live,mem.trans same⟩
    rw [sp,us]
    change c.cpu.regs.get .rsp-776#64+728#64+56#64 = c.cpu.regs.get .rsp+8#64
    bv_omega
  have grants : DataGrants c.authority release s := by
    rw [release_parts]
    refine ⟨⟨[],rfl,by simp⟩,release_grants c.authority u 728#64 7 live ?_⟩
    intro i hi
    rw [us]
    have baseSaved : (layout c.cpu).work+728#64 = (savedArea c.cpu).base := by
      rw [saved_area_base]
      change c.cpu.regs.get .rsp-776#64+728#64 = c.cpu.regs.get .rsp-48#64
      bv_omega
    rw [baseSaved]
    by_cases inside : i < 48
    · exact c.readStack _ (saved_inside c _ (caller_region_contains_offset _ (saved_valid c) i inside))
    · have addr : (savedArea c.cpu).base+BitVec.ofNat 64 i = (linkRegion c.cpu).base+BitVec.ofNat 64 (i-48) := by
        rw [saved_area_base]
        have bits : BitVec.ofNat 64 i = 48#64+BitVec.ofNat 64 (i-48) := by
          rw [show 48#64 = BitVec.ofNat 64 48 from rfl,← BitVec.ofNat_add,show 48+(i-48) = i by omega]
        rw [bits]
        change c.cpu.regs.get .rsp-48#64+(48#64+BitVec.ofNat 64 (i-48)) =
          c.cpu.regs.get .rsp+BitVec.ofNat 64 (i-48)
        bv_omega
      rw [addr]
      exact c.readLink _ (caller_region_contains_offset _ c.linkValid _ (by change i-48 < 8; omega))
  have code : checkFragment 1075 release = true := by decide +kernel
  obtain ⟨events,native,_,trace⟩ := wrapper_replay code pc (placed.images .wrapper)
    (c.codeRights .wrapper) grants result.live
  refine ⟨events,native,result,?_,trace⟩
  rw [out,Crypto.HMACSHA256.X86_64.restored_status]
  change (step (setImmediate .rax 0#64 5) s).regs.get .rax = _
  rw [set,Regs.get_set_same]
  rfl

end Crypto.BlsG1Add.Standard.X86_64.ADX
