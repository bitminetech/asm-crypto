import Proofs.BlsG2Add.X86Start
import Proofs.BlsG2Add.X86SelectCode
import Proofs.BlsG1Add.X86StandardReturn

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.BlsG1Add.Standard.X86_64 (release_grants)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_register restored_live
  pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory)

structure ReturnReady {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = (layout c.cpu).work
  live : s.ms = none
  link : s.mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p

private theorem release_parts : release = [zeroReg .rax] ++ returnCode 1064#64 7 := rfl

theorem wrapper_release {base : Val} (c : Invocation base) {s : Cpu} (pc : s.rip = base+1863#64)
    (placed : Placed c.cpu s) (ready : ReturnReady c s) :
    ∃ events, LinkedReplay (family base) c.authority s events (execute release s) ∧
      BlsG1Double.X86_64.Returned c.cpu s (execute release s) ∧
      (execute release s).regs.get .rax = 0#64 ∧ events = wrapperEvents release s := by
  let u := step (zeroReg .rax) s
  have set : step (zeroReg .rax) s =
    {s with
      regs := s.regs.set .rax 0,
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := {s.oracle with cursor := s.oracle.cursor+1},
      rip := s.rip+2#64} := by
    rw [zeroReg,step_xor_reg_reg .d .rax .rax (by exact ready.live)]
    simp [Value.writeView,Value.trunc]
  have us : u.regs.get .rsp = (layout c.cpu).work := by
    change (step (zeroReg .rax) s).regs.get .rsp = _
    rw [set,Regs.get_set_ne _ _ _ _ (by decide),ready.stack]
  have same : u.mem = s.mem := by
    change (step (zeroReg .rax) s).mem = s.mem
    rw [set]
  have live : u.ms = none := (congrArg Cpu.ms set).trans ready.live
  have back : u.regs.get .rsp+1064#64+48#64 = (linkRegion c.cpu).base := by
    rw [us]
    change c.cpu.regs.get .rsp-1112#64+1064#64+48#64 = c.cpu.regs.get .rsp
    bv_omega
  have target : canonical (u.mem.readSize .q (u.regs.get .rsp+1064#64+48#64)) = true := by
    rw [back,same,ready.link]
    exact c.returnCanonical
  have out : execute release s = restoredState u 1064#64 7 := by
    rw [release_parts,Crypto.Poly1305.X86_64.execute_append]
    exact caller_leave_execution u 1064#64 7 live target
  obtain ⟨sp,atLink,mem⟩ := restored_stack_and_link u 1064#64 7
  have regs : ∀ i : Fin 6, (restoredState u 1064#64 7).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
    intro i
    rw [restored_register]
    have addr : u.regs.get .rsp+1064#64+BitVec.ofNat 64 (8*(5 - i.val)) =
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
    change c.cpu.regs.get .rsp-1112#64+1064#64+56#64 = c.cpu.regs.get .rsp+8#64
    bv_omega
  have grants : DataGrants c.authority release s := by
    rw [release_parts]
    refine ⟨⟨[],rfl,by simp⟩,release_grants c.authority u 1064#64 7 live ?_⟩
    intro i hi
    rw [us]
    have baseSaved : (layout c.cpu).work+1064#64 = (savedArea c.cpu).base := by
      rw [saved_area_base]
      change c.cpu.regs.get .rsp-1112#64+1064#64 = c.cpu.regs.get .rsp-48#64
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
  have code : checkFragment 1863 release = true := by cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with | mk fast => cases fast <;> decide +kernel
  obtain ⟨events,native,_,trace⟩ := wrapper_replay code pc (by simpa only [Image.addr,c.pc] using placed.images .wrapper)
    (by simpa only [Image.addr,c.pc] using c.codeRights .wrapper) grants result.live
  refine ⟨events,native,result,?_,trace⟩
  rw [out,Crypto.HMACSHA256.X86_64.restored_status]
  change (step (zeroReg .rax) s).regs.get .rax = _
  rw [set,Regs.get_set_same]
  rfl

end Crypto.BlsG2Add.X86_64
