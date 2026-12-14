import Proofs.BlsFp2Sqrt.X86Status
import Proofs.KzgFrMul.X86Access
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction pop_step restoreSlot releaseFrame
  release_step restoredState restored_stack_and_link restored_live restored_status restored_register
  savedBase savedOffset pushedMemory frame_saved_word frame_saved_memory)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.Kzg.FrMul.X86_64 (DataGrants restore_grants)
open Crypto.AES128CTR.X86_64 (observations observations_length caller_return_public)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.BlsFp2Inverse.X86_64 (ReturnWords region_access)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def leave : List Instr := returnCode 200#64 7

theorem leave_code : CodePacket 697 leave := checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)

theorem leave_length : (leave.map Instr.len).sum = 18 := rfl

private theorem leave_grants {base : Val} {c : Invocation base} {s : Cpu}
    (live : s.ms = none) (stack : s.regs.get .rsp = (workArea c.cpu).base) :
    DataGrants c.authority leave s := by
  unfold leave returnCode
  refine ⟨⟨[],rfl,by simp⟩,?_⟩
  rw [release_step _ _ _ live]
  have moved : (releaseFrame s 200#64 7).regs.get .rsp = (frame c.cpu).base+BitVec.ofNat 64 1216 := by
    rw [releaseFrame,Regs.get_set_same,stack]
    change (frame c.cpu).base+1016#64+200#64 = _
    rw [BitVec.add_assoc]; rfl
  apply restore_grants returnSlots (frame c.cpu).base 1216 _ (by exact live) moved (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel) (by decide)
  intro off start aligned endAt
  by_cases internal : off+8 ≤ 1264
  · exact region_access _ (frame_valid c) false c.stackRead _ _ internal
  · have count : returnSlots.length = 6 := by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel
    have last : off = 1264 := by omega
    subst off
    have addr : (frame c.cpu).base + BitVec.ofNat 64 1264 = (returnArea c.cpu).base := by
      change c.cpu.regs.get .rsp-1264#64+1264#64 = _
      rw [BitVec.sub_add_cancel]
      rfl
    rw [addr]
    have grant := region_access _ c.returnSlot.extent false c.returnSlot.read 0 8 (by change 0+8 ≤ 8; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] using grant

private theorem pops_allowed {base : Val} (c : Invocation base) (slots : List (GPR × Nat))
    {s : Cpu} {off : Nat} (pc : s.rip = base+BitVec.ofNat 64 off) (live : s.ms = none)
    (rights : DataGrants c.authority (slots.map popInstruction ++ [returnInstr]) s)
    (fits : off+(((slots.map popInstruction ++ [returnInstr]).map Instr.len).sum) ≤ byteLength instructionBytes) :
    AllowedPacket base c.authority off (slots.map popInstruction ++ [returnInstr]) s
      (observations (slots.map popInstruction ++ [returnInstr]) s)
      (execute (slots.map popInstruction ++ [returnInstr]) s) := by
  induction slots generalizing s off with
  | nil =>
    obtain ⟨⟨data,seen,grant⟩,_⟩ := rights
    have expected : data = [⟨false,s.regs.get .rsp,8⟩] := Option.some.inj (seen.symm.trans rfl)
    subst data
    exact permitted_step c pc live (i := returnInstr) rfl grant fits ⟨rfl,rfl⟩
  | cons slot more ih =>
    obtain ⟨⟨data,seen,grant⟩,remaining⟩ := rights
    have expected : data = [⟨false,s.regs.get .rsp,8⟩] := Option.some.inj (seen.symm.trans rfl)
    subst data
    have progressed : (step (popInstruction slot) s).rip = base+BitVec.ofNat 64 (off+slot.2) := by
      rw [pop_step s slot live]
      change s.rip+BitVec.ofNat 64 slot.2 = _
      rw [pc,BitVec.ofNat_add,BitVec.add_assoc]
    have awake : (step (popInstruction slot) s).ms = none :=
      (congrArg Cpu.ms (pop_step s slot live)).trans live
    have room : off+slot.2+(((more.map popInstruction ++ [returnInstr]).map Instr.len).sum)
        ≤ byteLength instructionBytes := by simpa [popInstruction,Nat.add_assoc] using fits
    exact permitted_step c pc live (i := popInstruction slot) rfl grant (by change off+slot.2 ≤ _; omega) (ih progressed awake remaining room)

theorem leave_path {base : Val} {c : Invocation base} {s : Cpu} (ctx : Context c s)
    (pc : s.rip = base+697#64) (live : s.ms = none) (stack : s.regs.get .rsp = (workArea c.cpu).base) :
    LinkedReplay (family base) c.authority s (observations leave s) (execute leave s) := by
  have rights := leave_grants live stack
  obtain ⟨_,remaining⟩ := rights
  let release : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 200#64),7⟩
  have effect : step release s = releaseFrame s 200#64 7 := release_step _ _ _ live
  have next : (step release s).rip = base+BitVec.ofNat 64 704 := by
    rw [effect]
    change s.rip+7#64 = _
    rw [pc,BitVec.add_assoc]; rfl
  have active : (step release s).ms = none := (congrArg Cpu.ms effect).trans live
  have tail := pops_allowed c returnSlots next active remaining (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)
  have whole := permitted_step c (show s.rip = base+BitVec.ofNat 64 697 from pc) live (i := release)
    (data := []) rfl (by simp) (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel) tail
  exact wrapper_run c leave_code (loaded_wrapper_view (ctx.loaded .wrapper)) whole

private theorem saved_address (s : Cpu) : (savedArea s).base = savedBase s := by
  change s.regs.get .rsp-1264#64+1216#64 = s.regs.get .rsp-48#64
  bv_omega

theorem return_words {base : Val} {c : Invocation base} {s t : Cpu} (x : RootComputed c s)
    (tail : BeforeExit c s t) : ReturnWords c.cpu t := by
  have linkBytes (p : Val) (h : (returnArea c.cpu).Contains p) : t.mem.read p = c.cpu.mem.read p := by
    have noStack : ¬(frame c.cpu).Contains p := fun bad => c.exclusiveShared p (.inl bad) (.inr (.inr h))
    have noOutput : ¬(outputArea c.cpu).Contains p := fun bad => c.exclusiveShared p (.inr bad) (.inr (.inr h))
    have noChild : ¬(childFrame c.cpu).Contains p := fun hit => noStack
      (Crypto.HMACSHA256.regionSlice_inside _ _ _ (frame_valid c) (by change 0+1016 ≤ 1264; decide) p hit)
    have noSlot (i : Fin 4) : ¬(slot c.cpu i).Contains p := fun hit => noStack (slot_inside c i p hit)
    exact (tail.frame p noOutput).trans ((x.memory.frame p noChild noSlot).trans (captured_outside c p noStack))
  have savedBytes (p : Val) (h : (savedArea c.cpu).Contains p) :
      t.mem.read p = (execute capture c.cpu).mem.read p := by
    have held := Crypto.HMACSHA256.regionSlice_inside _ _ _ (frame_valid c) (by change 1216+48 ≤ 1264; decide) p h
    have outside : ¬(outputArea c.cpu).Contains p := fun bad => c.stackOutput p ⟨held,bad⟩
    have noChild : ¬(childFrame c.cpu).Contains p := fun bad =>
      regionSlices_disjoint (frame c.cpu) 0 1016 1216 48 (frame_valid c) (by decide)
        (by change 1216+48 ≤ 1264; decide) p ⟨bad,h⟩
    have noSlot (j : Fin 4) : ¬(slot c.cpu j).Contains p := fun bad =>
      regionSlices_disjoint (frame c.cpu) (1016+48*j.val) 48 1216 48 (frame_valid c)
        (by have := j.isLt; omega) (by change 1216+48 ≤ 1264; decide) p ⟨bad,h⟩
    exact (tail.frame p outside).trans (x.memory.frame p noChild noSlot)
  constructor
  · have same := read_word_of_agreement _ _ _ c.returnSlot.extent linkBytes 0 (by change 0+8 ≤ 8; decide)
    simpa only [returnArea,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] using same
  · intro i
    have extent : (savedArea c.cpu).Valid := regionSlice_valid _ _ _ (frame_valid c) (by change 1216+48 ≤ 1264; decide)
    have bound : savedOffset i+8 ≤ (savedArea c.cpu).bytes := by
      change 8*(5 - i.val)+8 ≤ 48
      omega
    have same := read_word_of_agreement _ _ _ extent savedBytes (savedOffset i) bound
    rw [saved_address,(capture_effect c.cpu c.active).memory,← frame_saved_memory .entry c.cpu,
      frame_saved_word .entry c.cpu i] at same
    exact same

end Crypto.BlsFp2Sqrt.X86_64
