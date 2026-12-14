import Proofs.AES128CTR.X86LeafGeometry
import Proofs.AES128CTR.X86EncryptRound

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxRecDepth 8192 in
theorem encrypt_round_targets_of_image {base : Val} (image : canonicalSpan base (literalsOffset + literals.size)) :
    EncryptRoundTargets base := by
  refine ⟨image _ (by decide), ?_, image _ (by decide), image _ (by decide), image _ (by decide), image _ (by decide)⟩
  intro off fit
  rw [← show BitVec.ofNat 64 125 = 125#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  have within : sboxOffset + (125 + ((sboxOperations.map sboxSpan).sum + 29)) ≤ literalsOffset + literals.size :=
    by decide +kernel
  exact image _ (by omega)

def roundStackRegion (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 360
def roundDataRegion (s : Cpu) : Region := planeRegion (s.regs.get .rbp)
def roundKeyRegion (s : Cpu) : Region := planeRegion (encryptMixKey s)

structure EncryptRoundLayout (base : Val) (s : Cpu) : Prop where
  stack : (roundStackRegion s).Valid
  data : (roundDataRegion s).Valid
  key : (roundKeyRegion s).Valid
  literals : (literalRegion base).Valid
  stackData : (roundStackRegion s).Disjoint (roundDataRegion s)
  stackKey : (roundStackRegion s).Disjoint (roundKeyRegion s)
  stackLiterals : (roundStackRegion s).Disjoint (literalRegion base)
  keyData : (roundKeyRegion s).Disjoint (roundDataRegion s)
  literalsData : (literalRegion base).Disjoint (roundDataRegion s)

private theorem round_link_slice (s : Cpu) :
    regionSlice (roundStackRegion s) 352 8 = ⟨encryptCallStack s, 8⟩ :=
  Crypto.HMACSHA256.stackRegion_slice _ 360 352 8 (by decide)

private theorem round_mix_slice (s : Cpu) :
    regionSlice (roundStackRegion s) 280 64 = ⟨encryptCallStack s - 72#64, 64⟩ := by
  rw [roundStackRegion, Crypto.HMACSHA256.stackRegion_slice _ 360 280 64 (by decide)]
  change (⟨s.regs.get .rsp - 80#64, 64⟩ : Region) = ⟨s.regs.get .rsp - 8#64 - 72#64, 64⟩
  rw [BitVec.sub_sub]
  rfl

private theorem round_sbox_region (s ready : Cpu) (stack : ready.regs.get .rsp = encryptCallStack s) :
    sboxFrameRegion ready = roundStackRegion s := by
  unfold sboxFrameRegion sboxStack leafStack roundStackRegion stackRegion
  rw [stack, encryptCallStack, BitVec.sub_sub, BitVec.sub_sub]
  rfl

private theorem round_key_after_sbox {s t : Cpu} (schedule : t.regs.get .rbx = s.regs.get .rbx)
    (index : t.regs.get .r12 = s.regs.get .r12) : encryptMixKey t = encryptMixKey s := by
  unfold encryptMixKey
  rw [schedule, index]

attribute [local irreducible] encryptSboxEntry executeSbox encryptMixEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem encrypt_round_access_of_regions (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = encryptPC base 0x3b) (image : canonicalSpan base (literalsOffset + literals.size))
    (loaded : CtrLiteralsLoaded base s.mem) (r : EncryptRoundLayout base s) :
    EncryptRoundAccess base s := by
  let entry := encryptSboxEntry s
  let sub := encryptSubstituted s
  let raw := encryptMixEntry sub
  let ready := mixSelected raw
  let link := regionSlice (roundStackRegion s) 352 8
  let scratch := regionSlice (roundStackRegion s) 280 64
  have targets := encrypt_round_targets_of_image image
  obtain ⟨call, data, kept⟩ := encrypt_sbox_call_effect base s live pc targets.sbox
  have frame : sboxFrameRegion entry = roundStackRegion s := round_sbox_region s entry call.stack
  have floor : sboxStack (encryptSboxEntry s) = (roundStackRegion s).base := congrArg Region.base frame
  have saved := sbox_separation_of_regions entry (by rw [frame]; exact r.stack)
    (by rw [data]; exact r.data) (by rw [frame, data]; exact r.stackData)
  have code : canonicalSpan (entry.rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [call.pc]; exact targets.sboxCode
  have ret : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true := by
    rw [call.link]; exact targets.afterSbox
  obtain ⟨_, sp, returned, r12, _, _, _, subLive, nonvol, unchanged⟩ :=
    sbox_leaf_effect entry call.live saved code ret
  have subSP : sub.regs.get .rsp = s.regs.get .rsp := by
    change (executeSbox entry).regs.get .rsp = _
    rw [sp, call.stack, encryptCallStack, BitVec.sub_add_cancel]
  have subPC : sub.rip = encryptPC base 0x43 := returned.trans call.link
  have subData : sub.regs.get .rbp = s.regs.get .rbp :=
    (nonvol .rbp (Or.inr rfl)).trans (kept _ (by decide) (by decide))
  have subKey : encryptMixKey sub = encryptMixKey s :=
    round_key_after_sbox ((nonvol .rbx (.inl rfl)).trans (kept _ (by decide) (by decide)))
      (r12.trans (kept _ (by decide) (by decide)))
  obtain ⟨second, arg, key, selectorPtr, _⟩ := encrypt_mix_call_effect base sub subLive subPC targets.mix
  have outSP : ready.regs.get .rsp = encryptCallStack s := by rw [mix_selected_reg _ _ (by decide), second.stack, encryptCallStack, subSP]; rfl
  have output : planeRegion (ready.regs.get .rdi) = roundDataRegion s := by rw [mix_selected_reg _ _ (by decide), arg, subData]; rfl
  have keyRegion : planeRegion (ready.regs.get .rsi) = roundKeyRegion s := by rw [mix_selected_reg _ _ (by decide), key, subKey]; rfl
  have scratchRegion : mixScratchRegion ready = scratch := by
    rw [show scratch = _ from round_mix_slice s]
    unfold mixScratchRegion mixStack planeRegion
    rw [outSP]
  have linkRegion' : linkRegion ready = link := by
    rw [show link = _ from round_link_slice s]
    unfold linkRegion
    rw [outSP]
  have linkValid : link.Valid := regionSlice_valid _ _ _ r.stack (by change _ ≤ 360; decide)
  have scratchValid : scratch.Valid := regionSlice_valid _ _ _ r.stack (by change _ ≤ 360; decide)
  have inLink := regionSlice_inside (roundStackRegion s) 352 8 r.stack (by change _ ≤ 360; decide)
  have inScratch := regionSlice_inside (roundStackRegion s) 280 64 r.stack (by change _ ≤ 360; decide)
  have loadedAtMix : CtrLiteralsLoaded base raw.mem := by
    intro i
    let p := (literalRegion base).base + BitVec.ofNat 64 i.val
    have here : (literalRegion base).Contains p := caller_region_contains_offset _ r.literals _ i.isLt
    have awayStack := caller_outside_delta _ r.stack p (fun hit => r.stackLiterals p ⟨hit, here⟩)
    have awayData := caller_outside_delta _ r.data p (fun hit => r.literalsData p ⟨here, hit⟩)
    have awayLink : 8 ≤ (p - encryptCallStack s).toNat := by
      have delta := caller_outside_delta link linkValid p (fun h => r.stackLiterals p ⟨inLink p h, here⟩)
      rw [show link = _ from round_link_slice s] at delta
      exact delta
    have first : entry.mem.read p = s.mem.read p := call.outside p awayLink
    have middle : sub.mem.read p = entry.mem.read p := by
      apply unchanged
      · rw [floor]
        exact Nat.le_trans (by decide : 352 ≤ 360) awayStack
      · rw [data]; exact awayData
    have finish : raw.mem.read p = sub.mem.read p := by
      apply second.outside
      rw [encryptCallStack, subSP]
      exact awayLink
    exact finish.trans (middle.trans (first.trans (loaded i)))
  have mix : MixLeafAccess base ready := by
    apply mix_access_of_regions base ready second.live image loadedAtMix
    · rw [output]; exact r.data
    · rw [keyRegion]; exact r.key
    · rw [scratchRegion]; exact scratchValid
    · rw [linkRegion']; exact linkValid
    · exact r.literals
    · rw [scratchRegion, output]; exact disjoint_subsets r.stackData inScratch (fun _ h => h)
    · rw [keyRegion, output]; exact r.keyData
    · rw [keyRegion, scratchRegion]
      exact disjoint_subsets (regions_disjoint_swap r.stackKey) (fun _ h => h) inScratch
    · rw [linkRegion', output]; exact disjoint_subsets r.stackData inLink (fun _ h => h)
    · rw [linkRegion', scratchRegion]
      exact regions_disjoint_swap (regionSlices_disjoint _ _ _ _ _ r.stack (by decide) (by change _ ≤ 360; decide))
    · rw [output]; exact r.literalsData
    · rw [scratchRegion]
      exact disjoint_subsets (regions_disjoint_swap r.stackLiterals) (fun _ h => h) inScratch
  have selector : mixSelector raw = if s.regs.get .r12 = 10#64 then 0#64 else 1#64 := by
    unfold mixSelector
    rw [show raw.regs.get .rdx = _ from selectorPtr]
    have same : sub.regs.get .r12 = s.regs.get .r12 := r12.trans (kept _ (by decide) (by decide))
    rw [same]
    by_cases final : s.regs.get .r12 = 10#64
    · rw [if_pos final, show (s.regs.get .r12 != 10#64) = false by simp only [bne, final, beq_self_eq_true, Bool.not_true]]
      exact loaded_bitslice_direction base raw.mem loadedAtMix false
    · rw [if_neg final, show (s.regs.get .r12 != 10#64) = true by simp [bne, final]]
      exact loaded_bitslice_direction base raw.mem loadedAtMix true
  refine ⟨saved, mix, selector, ?_, ?_⟩
  · intro i j
    have away := plane_region_outside r.data linkValid
      (disjoint_subsets (regions_disjoint_swap r.stackData) (fun _ h => h) inLink) i j
    rw [show link = _ from round_link_slice s] at away
    exact away
  · intro i j
    have pushed := plane_region_outside r.key linkValid
      (disjoint_subsets (regions_disjoint_swap r.stackKey) (fun _ h => h) inLink) i j
    rw [show link = _ from round_link_slice s] at pushed
    have box := plane_region_outside r.key r.stack (regions_disjoint_swap r.stackKey) i j
    exact ⟨pushed, by rw [floor]; exact Nat.le_trans (by decide : 352 ≤ 360) box,
      plane_region_outside r.key r.data r.keyData i j⟩

end Crypto.AES128CTR.X86_64
