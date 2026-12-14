import Proofs.BlsG1AddAffine.X86ADXDecisions
import Proofs.BlsG1Add.X86StandardReturn

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_live restored_register
  pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.BlsG1Add.Standard.X86_64 (clear_register release_grants)

def release := [zeroResult] ++ returnCode 632#64 7

theorem release_code : checkFragment 0x67f release = true := by decide +kernel

structure Returned (entry before after : Cpu) : Prop where
  pc : after.rip = entry.mem.readSize .q (entry.regs.get .rsp)
  stack : after.regs.get .rsp = entry.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, after.regs.get (savedReg i) = entry.regs.get (savedReg i)
  status : after.regs.get .rax = 0#64
  live : after.ms = none
  memory : after.mem = before.mem

theorem return_effect (entry s : Cpu) (live : s.ms = none)
    (stack : s.regs.get .rsp = entry.regs.get .rsp-680#64)
    (target : canonical (s.mem.readSize .q (entry.regs.get .rsp)) = true)
    (link : s.mem.readSize .q (entry.regs.get .rsp) = entry.mem.readSize .q (entry.regs.get .rsp))
    (valid : (savedArea entry).Valid)
    (saved : ∀ p, (savedArea entry).Contains p → s.mem.read p = (pushedMemory entry 6).read p) :
    Returned entry s (execute release s) := by
  let t := step zeroResult s
  have zeroed := clear_register s .rax live
  have sameSp : t.regs.get .rsp = s.regs.get .rsp := by
    change (step zeroResult s).regs.get .rsp = _
    rw [zeroResult, zeroed,Regs.get_set_ne _ _ _ _ (by decide)]
  have sameMem : t.mem = s.mem := by change (step zeroResult s).mem = _; rw [zeroResult, zeroed]
  have nextLive : t.ms = none := (congrArg Cpu.ms zeroed).trans live
  have back : t.regs.get .rsp+632#64+48#64 = entry.regs.get .rsp := by rw [sameSp,stack]; bv_omega
  have canonicalLink : canonical (t.mem.readSize .q (t.regs.get .rsp+632#64+48#64)) = true := by
    rw [back,sameMem]; exact target
  have run : execute release s = restoredState t 632#64 7 := by
    unfold release
    rw [Crypto.Poly1305.X86_64.execute_append]
    exact caller_leave_execution t 632#64 7 nextLive canonicalLink
  obtain ⟨sp,pc,mem⟩ := restored_stack_and_link t 632#64 7
  rw [run]
  refine ⟨?_,?_,?_,?_,(restored_live ..).trans nextLive,mem.trans sameMem⟩
  · rw [pc,back,sameMem,link]
  · rw [sp,sameSp,stack]
    bv_omega
  · intro i
    rw [restored_register]
    have addr : t.regs.get .rsp+632#64+BitVec.ofNat 64 (8*(5-i.val)) =
        (savedArea entry).base+BitVec.ofNat 64 (savedOffset i) := by
      rw [sameSp,stack]
      rw [saved_area_base]
      unfold savedBase savedOffset
      bv_omega
    rw [addr,sameMem]
    have contents : s.mem.readSize .q ((savedArea entry).base+BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory entry 6).readSize .q ((savedArea entry).base+BitVec.ofNat 64 (savedOffset i)) := by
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
    rw [contents,saved_area_base,← frame_saved_memory .entry]
    exact frame_saved_word .entry entry i
  · rw [Crypto.HMACSHA256.X86_64.restored_status]
    change (step zeroResult s).regs.get .rax = _
    rw [zeroResult, zeroed,Regs.get_set_same]
    rfl

structure CanReturn {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base + 0x67f#64
  stack : s.regs.get .rsp = (layout c.cpu).work
  live : s.ms = none
  placed : Placed base s
  link : s.mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p

theorem finish {base : Val} (c : Invocation base) {s : Cpu} (ready : CanReturn c s) :
    LinkedReplay (family base) c.authority s (wrapperEvents release s) (execute release s) ∧
      Returned c.cpu s (execute release s) := by
  have sp : s.regs.get .rsp = c.cpu.regs.get .rsp-680#64 := ready.stack
  have canonicalLink : canonical (s.mem.readSize .q (c.cpu.regs.get .rsp)) = true := by
    rw [show c.cpu.regs.get .rsp = (linkRegion c.cpu).base from rfl, ready.link]
    exact c.returnCanonical
  have returned := return_effect c.cpu s ready.live sp canonicalLink ready.link (saved_valid c) ready.saved
  have grants : DataGrants c.authority release s := by
    rw [release, data_grants_append]
    refine ⟨⟨⟨[],rfl,by simp⟩,trivial⟩, ?_⟩
    rw [show execute [zeroResult] s = step zeroResult s from rfl, zeroResult, clear_register s .rax ready.live]
    apply release_grants _ _ _ _ (by exact ready.live)
    intro i fits
    change BlsG1Add.Standard.X86_64.ReadByte c.authority ((s.regs.set .rax 0).get .rsp+632#64+BitVec.ofNat 64 i)
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp),sp]
    by_cases saved : i < 48
    · have addr : c.cpu.regs.get .rsp-680#64+632#64+BitVec.ofNat 64 i =
          (savedArea c.cpu).base+BitVec.ofNat 64 i := by
        rw [saved_area_base]
        unfold savedBase
        bv_omega
      rw [addr]
      exact c.readStack _ (saved_inside c _ (caller_region_contains_offset _ (saved_valid c) _ saved))
    · have addr : c.cpu.regs.get .rsp-680#64+632#64+BitVec.ofNat 64 i =
          (linkRegion c.cpu).base+BitVec.ofNat 64 (i-48) := by
        have eq : i = (i-48)+48 := by omega
        rw [show (linkRegion c.cpu).base = c.cpu.regs.get .rsp from rfl, eq, BitVec.ofNat_add]
        simp only [Nat.add_sub_cancel]
        bv_omega
      rw [addr]
      exact c.readLink _ (caller_region_contains_offset _ c.linkValid _ (by change _ < 8; omega))
  obtain ⟨_,path,_,rfl⟩ := wrapper_replay release_code ready.pc (ready.placed.images .wrapper)
    (c.codeRights .wrapper) grants returned.live
  exact ⟨path,returned⟩

end Crypto.BlsG1AddAffine.X86_64.ADX
