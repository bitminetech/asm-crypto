import Proofs.AES128CTR.X86EncryptRoundGeometry
import Proofs.AES128CTR.X86EncryptLeaf
import Proofs.AES128CTR.X86CalleeRegions

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

structure Encrypt4Layout (base : Val) (s : Cpu) : Prop where
  stackValid : (encryptStackRegion s).Valid
  dataValid : (encryptBufferRegion s).Valid
  keyValid : (encryptScheduleRegion s).Valid
  literalsValid : (literalRegion base).Valid
  stackData : (encryptStackRegion s).Disjoint (encryptBufferRegion s)
  stackKey : (encryptStackRegion s).Disjoint (encryptScheduleRegion s)
  stackLiterals : (encryptStackRegion s).Disjoint (literalRegion base)
  keyData : (encryptScheduleRegion s).Disjoint (encryptBufferRegion s)
  literalsData : (literalRegion base).Disjoint (encryptBufferRegion s)

private theorem work_slice (s : Cpu) :
    regionSlice (encryptStackRegion s) 0 360 = stackRegion (encrypt4WorkTop s) 360 := by
  simp [encryptStackRegion, regionSlice, stackRegion]

private theorem save_slice (s : Cpu) :
    regionSlice (encryptStackRegion s) 368 48 = ⟨savedBase s, 48⟩ := by
  change (⟨(s.regs.get .rsp - 48#64 - 8#64 - 360#64) + 368#64, 48⟩ : Region) = ⟨s.regs.get .rsp - 48#64, 48⟩
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem return_slice (s : Cpu) :
    regionSlice (encryptStackRegion s) 416 8 = linkRegion s := by
  change (⟨(s.regs.get .rsp - 48#64 - 8#64 - 360#64) + 416#64, 8⟩ : Region) = ⟨s.regs.get .rsp, 8⟩
  rw [BitVec.sub_sub, BitVec.sub_sub, show 48#64 + (8#64 + 360#64) = 416#64 from rfl, BitVec.sub_add_cancel]

private theorem call_slice (s : Cpu) :
    regionSlice (encryptStackRegion s) 352 8 = ⟨encrypt4WorkTop s - 8#64, 8⟩ := by
  change (⟨(encrypt4WorkTop s - 360#64) + 352#64, 8⟩ : Region) = ⟨encrypt4WorkTop s - 8#64, 8⟩
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem transpose_slice (s ready : Cpu) (stack : ready.regs.get .rsp = encrypt4WorkTop s - 8#64) :
    regionSlice (encryptStackRegion s) 320 40 = bitsliceFrameRegion ready := by
  unfold bitsliceFrameRegion leafStack
  rw [stack]
  change (⟨(encrypt4WorkTop s - 360#64) + 320#64, 40⟩ : Region) = ⟨encrypt4WorkTop s - 8#64 - 32#64, 40⟩
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem slot_valid (s : Cpu) {base : Val} (r : Encrypt4Layout base s) (i : Fin 11) :
    let slot := planeRegion (s.regs.get .rdi + BitVec.ofNat 64 (64 * i.val))
    slot.Valid ∧ ∀ p, slot.Contains p → (encryptScheduleRegion s).Contains p := by
  have fit : 64 * i.val + 64 ≤ (encryptScheduleRegion s).bytes := by have := i.isLt; change _ ≤ 704; omega
  exact ⟨regionSlice_valid _ _ _ r.keyValid fit, regionSlice_inside _ _ _ r.keyValid fit⟩

private theorem work_outside (base : Val) (s : Cpu) (r : Encrypt4Layout base s) (i : Fin 11) (j k : Fin 8) :
    let p := laneAddress (s.regs.get .rdi + BitVec.ofNat 64 (64 * i.val)) j + BitVec.ofNat 64 k.val
    OutsideEncrypt4Work s p ∧ 48 ≤ (p - savedBase s).toNat := by
  obtain ⟨valid, inside⟩ := slot_valid s r i
  have work := regionSlice_valid (encryptStackRegion s) 0 360 r.stackValid (by change _ ≤ 424; decide)
  have save := regionSlice_valid (encryptStackRegion s) 368 48 r.stackValid (by change _ ≤ 424; decide)
  have stackApart := regions_disjoint_swap r.stackKey
  have workApart := disjoint_subsets stackApart inside
    (regionSlice_inside _ 0 360 r.stackValid (by change _ ≤ 424; decide))
  have saveApart := disjoint_subsets stackApart inside
    (regionSlice_inside _ 368 48 r.stackValid (by change _ ≤ 424; decide))
  have off := plane_region_outside valid work workApart j k
  have offSave := plane_region_outside valid save saveApart j k
  rw [work_slice] at off
  rw [save_slice] at offSave
  exact ⟨⟨plane_region_outside valid r.dataValid (disjoint_subsets r.keyData inside (fun _ h => h)) j k, off⟩, offSave⟩

private theorem stack_subrange_outside {base : Val} {s : Cpu} (r : Encrypt4Layout base s)
    (p : Val) (off : ¬(encryptStackRegion s).Contains p) (start size : Nat) (fit : start + size ≤ 424) :
    size ≤ (p - (regionSlice (encryptStackRegion s) start size).base).toNat :=
  caller_outside_delta _ (regionSlice_valid _ _ _ r.stackValid fit) p
    (fun h => off (regionSlice_inside _ _ _ r.stackValid fit p h))

private theorem call_outside {base : Val} {s : Cpu} (r : Encrypt4Layout base s)
    (p : Val) (off : ¬(encryptStackRegion s).Contains p) :
    8 ≤ (p - (encrypt4WorkTop s - 8#64)).toNat := by
  have delta := stack_subrange_outside r p off 352 8 (by decide)
  rw [call_slice] at delta
  exact delta

private theorem data_outside_call {base : Val} {s : Cpu} (r : Encrypt4Layout base s) (i j : Fin 8) :
    8 ≤ (laneAddress (encrypt4Buffer s) i + BitVec.ofNat 64 j.val - (encrypt4WorkTop s - 8#64)).toNat :=
  call_outside r _ (fun h => r.stackData _ ⟨h, plane_region_byte _ r.dataValid i j⟩)

set_option maxRecDepth 8192 in
private theorem bitslice_access_at_call (base : Val) (s before ready : Cpu) {link : Val}
    (r : Encrypt4Layout base s) (image : canonicalSpan base (literalsOffset + literals.size))
    (call : EncryptCallEffect before ready link (encryptBitslicePC base))
    (stack : before.regs.get .rsp = encrypt4WorkTop s) (data : ready.regs.get .rdi = encrypt4Buffer s)
    (loaded : CtrLiteralsLoaded base before.mem) (inverse : Bool)
    (direction : ready.regs.get .rsi = bitsliceDirectionAddress base inverse) : EncryptBitsliceAccess base ready inverse := by
  have frame := transpose_slice s ready (by rw [call.stack, encryptCallStack, stack])
  have valid : (bitsliceFrameRegion ready).Valid := by
    rw [← frame]; exact regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 424; decide)
  have inside : ∀ p, (bitsliceFrameRegion ready).Contains p → (encryptStackRegion s).Contains p := by
    rw [← frame]; exact regionSlice_inside _ _ _ r.stackValid (by change _ ≤ 424; decide)
  have literals : CtrLiteralsLoaded base ready.mem := by
    intro i
    have here := caller_region_contains_offset _ r.literalsValid i.val i.isLt
    have away := call_outside r _ (fun h => r.stackLiterals _ ⟨h, here⟩)
    rw [call.outside _ (by rw [encryptCallStack, stack]; exact away), loaded i]
  have fit : (if inverse then 160 else 152) + 8 ≤ (literalRegion base).bytes := by change _ ≤ 168; split <;> omega
  have slice := bitslice_direction_slice base inverse
  have modeValid : (⟨ready.regs.get .rsi, 8⟩ : Region).Valid := by
    rw [direction, ← slice]
    exact regionSlice_valid _ _ _ r.literalsValid fit
  have modeInside : ∀ p, (⟨ready.regs.get .rsi, 8⟩ : Region).Contains p → (literalRegion base).Contains p := by
    rw [direction, ← slice]
    exact regionSlice_inside _ _ _ r.literalsValid fit
  exact ⟨bitslice_branches_of_image image, loaded_bitslice_literals base ready.mem literals,
    bitslice_separation_of_regions base ready call.pc valid (by rw [data]; exact r.dataValid) r.literalsValid
      (by rw [data]; exact disjoint_subsets r.stackData inside (fun _ h => h))
      (disjoint_subsets r.stackLiterals inside (fun _ h => h)) modeValid
      (disjoint_subsets r.stackLiterals inside modeInside), direction,
    by rw [direction]; exact loaded_bitslice_direction base ready.mem literals inverse⟩

attribute [local irreducible] encryptForwardEntry executeBitslice encrypt4AtRounds runEncryptRounds encryptInverseEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
private theorem encrypt_prepare_access_of_regions (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = encryptPC base 0) (r : Encrypt4Layout base s)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem) :
    Encrypt4PrepareAccess base s := by
  let opened := encrypt4Enter s
  let ready := encryptForwardEntry opened
  let packed := encrypt4Forward s
  let initial := encrypt4FirstKey s
  have prologue : opened = _ := caller_enter_execution s 8#64 4 live
  obtain ⟨status, cursor, regs, mem⟩ := entered_caller_state s 8#64 4
  have running : opened.ms = none := (congrArg Cpu.ms prologue).trans (status.trans live)
  have openedPC : opened.rip = encryptPC base 0xe := by
    rw [prologue, cursor, pc, encryptPC, encryptPC, BitVec.add_assoc]
    rfl
  have kind (g : GPR) (away : g ≠ .rsp) : opened.regs.get g = s.regs.get g := by
    rw [prologue, regs]
    exact Regs.get_set_ne _ _ _ _ away.symm
  have sp : opened.regs.get .rsp = encrypt4WorkTop s := by rw [prologue, regs, Regs.get_set_same]; rfl
  have savedLiterals : CtrLiteralsLoaded base opened.mem := by
    intro i
    have here := caller_region_contains_offset _ r.literalsValid i.val i.isLt
    have off := stack_subrange_outside r _ (fun h => r.stackLiterals _ ⟨h, here⟩) 368 48 (by decide)
    rw [save_slice] at off
    rw [show opened.mem = pushedMemory s 6 from (congrArg Cpu.mem prologue).trans mem,
      encrypt4_pushes_outside s _ off, loaded i]
  have target : canonical (encryptBitslicePC base) = true := image _ (by decide)
  have after : canonical (encryptPC base 0x23) = true := image _ (by decide)
  have loop : canonical (encryptPC base 0x25) = true := image _ (by decide)
  obtain ⟨call, key, data, arg, mode⟩ := encrypt_forward_call_effect base opened openedPC running target
  have ptr : ready.regs.get .rdi = encrypt4Buffer s := arg.trans (kind _ (by decide))
  have access := bitslice_access_at_call base s opened ready r image call sp ptr savedLiterals false mode
  have outLink (i j : Fin 8) :
      8 ≤ (laneAddress (encrypt4Buffer s) i + BitVec.ofNat 64 j.val - encryptCallStack opened).toNat := by
    rw [encryptCallStack, sp]; exact data_outside_call r i j
  obtain ⟨_, _, _, forwardLive, keeps, _⟩ :=
    encrypt_bitslice_call base opened ready (encrypt4Buffer s) (encryptPC base 0x23) false call ptr access after outLink
  have rbp : packed.regs.get .rbp = encrypt4Buffer s := (keeps .rbp (.inr rfl)).trans (data.trans (kind _ (by decide)))
  have rbx : packed.regs.get .rbx = s.regs.get .rdi := (keeps .rbx (.inl rfl)).trans (key.trans (kind _ (by decide)))
  have shape := (mix_reset_effect packed forwardLive).1
  have reg (g : GPR) (ne : g ≠ .rcx) : initial.regs.get g = packed.regs.get g := by
    rw [show initial.regs = _ from shape]
    exact Regs.get_set_ne _ _ _ _ ne.symm
  refine ⟨access, ?_, target, after, loop, ?_, outLink, work_outside base s r⟩
  · unfold FirstKeySeparation
    rw [(reg .rbx (by decide)).trans rbx, (reg .rbp (by decide)).trans rbp]
    intro i j k
    obtain ⟨valid, inside⟩ := slot_valid s r 0
    simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero] at valid inside
    exact regions_lane_outside valid r.dataValid (disjoint_subsets r.keyData inside (fun _ h => h))
      i j k (by change 64 ≤ 64; decide) (by change 64 ≤ 64; decide)
  · intro i j
    have here := plane_region_byte _ r.dataValid i j
    have away := stack_subrange_outside r _ (fun h => r.stackData _ ⟨h, here⟩) 368 48 (by decide)
    rw [save_slice] at away
    exact away

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem round_prefix_access (base : Val) (s start : Cpu) (r : Encrypt4Layout base s)
    (image : canonicalSpan base (literalsOffset + literals.size))
    (index : start.regs.get .r12 = 1#64) (cursor : start.rip = encryptPC base 0x3b) (active : start.ms = none)
    (key : start.regs.get .rbx = s.regs.get .rdi) (data : start.regs.get .rbp = encrypt4Buffer s)
    (sp : start.regs.get .rsp = encrypt4WorkTop s) (outside : EncryptScheduleOutside start)
    (initialLiterals : CtrLiteralsLoaded base start.mem)
    (literalRound : ∀ i : Fin literals.size, OutsideEncryptRound start ((literalRegion base).base + BitVec.ofNat 64 i.val)) :
    ∀ r : Fin 10, EncryptRoundAccess base (runEncryptRounds start r.val) := by
  have targets := encrypt_round_targets_of_image image
  have workValid : (stackRegion (encrypt4WorkTop s) 360).Valid := by
    rw [← work_slice]; exact regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 424; decide)
  have insideWork : ∀ p, (stackRegion (encrypt4WorkTop s) 360).Contains p → (encryptStackRegion s).Contains p := by
    rw [← work_slice]; exact regionSlice_inside _ _ _ r.stackValid (by change _ ≤ 424; decide)
  have rounds (n : Nat) : ∀ j : Fin 10, j.val < n → EncryptRoundAccess base (runEncryptRounds start j.val) := by
    induction n with
    | zero => intro j fit; omega
    | succ n ih =>
      intro j fit
      by_cases earlier : j.val < n
      · exact ih j earlier
      · let now := runEncryptRounds start j.val
        have old := encrypt_round_prefix_effect base start index cursor active targets outside j.val j.isLt.le
          (fun k hk => ih k (by omega))
        obtain ⟨_, regs, nowSP, count, running, next, preserved⟩ := old
        have onLoop : now.rip = encryptPC base 0x3b := by rw [show now.rip = _ from next, if_pos j.isLt]
        have stack : roundStackRegion now = stackRegion (encrypt4WorkTop s) 360 := by
          unfold roundStackRegion
          rw [show now.regs.get .rsp = _ from nowSP.trans sp]
        have buffer : roundDataRegion now = encryptBufferRegion s := by
          unfold roundDataRegion
          rw [show now.regs.get .rbp = _ from (regs .rbp (Or.inr (Or.inl rfl))).trans data]
          rfl
        let slot := Fin.ofNat 11 (j.val + 1)
        have address : roundKeyRegion now = planeRegion (s.regs.get .rdi + BitVec.ofNat 64 (64 * slot.val)) := by
          unfold roundKeyRegion encryptMixKey
          rw [show now.regs.get .rbx = _ from (regs .rbx (Or.inl rfl)).trans key,
            show now.regs.get .r12 = _ from count, encrypt_key_index j]
        obtain ⟨valid, included⟩ := slot_valid s r slot
        have liveLiterals : CtrLiteralsLoaded base now.mem := fun i =>
          (preserved _ (literalRound i)).trans (initialLiterals i)
        apply encrypt_round_access_of_regions base now running onLoop image liveLiterals
        refine ⟨by rw [stack]; exact workValid, by rw [buffer]; exact r.dataValid, by rw [address]; exact valid,
          r.literalsValid, ?_, ?_, ?_, ?_, ?_⟩
        · rw [stack, buffer]; exact disjoint_subsets r.stackData insideWork (fun _ h => h)
        · rw [stack, address]; exact disjoint_subsets r.stackKey insideWork included
        · rw [stack]; exact disjoint_subsets r.stackLiterals insideWork (fun _ h => h)
        · rw [address, buffer]; exact disjoint_subsets r.keyData included (fun _ h => h)
        · rw [buffer]; exact r.literalsData
  exact fun j => rounds 10 j j.isLt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem encrypt4_access_of_regions (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = encryptPC base 0) (r : Encrypt4Layout base s)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem) :
    Encrypt4Access base s := by
  let start := encrypt4AtRounds s
  have prep := encrypt_prepare_access_of_regions base s live pc r image loaded
  obtain ⟨_, _, key, data, sp, index, cursor, active, frame⟩ := encrypt4_prepare_effect base s live pc prep
  have targets := encrypt_round_targets_of_image image
  have outside : EncryptScheduleOutside start := by
    intro i j k
    unfold encryptScheduleAddress
    rw [show start.regs.get .rbx = _ from key]
    have off := (prep.scheduleOutside i j k).1
    exact ⟨by rw [show start.regs.get .rbp = _ from data]; exact off.buffer,
      by rw [show start.regs.get .rsp = _ from sp]; exact off.stack⟩
  have literalsOutside (i : Fin literals.size) :
      let p := (literalRegion base).base + BitVec.ofNat 64 i.val
      OutsideEncrypt4Work s p ∧ 48 ≤ (p - savedBase s).toNat := by
    let p := (literalRegion base).base + BitVec.ofNat 64 i.val
    have here := caller_region_contains_offset _ r.literalsValid i.val i.isLt
    have over : ¬(encryptStackRegion s).Contains p := fun h => r.stackLiterals p ⟨h, here⟩
    have around := stack_subrange_outside r p over 0 360 (by decide)
    have pushed := stack_subrange_outside r p over 368 48 (by decide)
    rw [work_slice] at around
    rw [save_slice] at pushed
    exact ⟨⟨caller_outside_delta _ r.dataValid p (fun h => r.literalsData p ⟨here, h⟩), around⟩, pushed⟩
  have initialLiterals : CtrLiteralsLoaded base start.mem := by
    intro i
    obtain ⟨off, pushed⟩ := literalsOutside i
    exact (frame _ off).trans ((encrypt4_pushes_outside s _ pushed).trans (loaded i))
  have literalRound (i : Fin literals.size) :
      OutsideEncryptRound start ((literalRegion base).base + BitVec.ofNat 64 i.val) := by
    have off := (literalsOutside i).1
    exact ⟨by rw [show start.regs.get .rbp = _ from data]; exact off.buffer,
      by rw [show start.regs.get .rsp = _ from sp]; exact off.stack⟩
  have access := round_prefix_access base s start r image index cursor active key data sp outside initialLiterals literalRound
  have finished := encrypt_rounds_effect base start index cursor active targets access outside 10 (by decide)
  dsimp only at finished
  have doneEq : runEncryptRounds start 10 = encrypt4Rounds s := rfl
  rw [doneEq] at finished
  generalize doneEq' : encrypt4Rounds s = done at finished
  obtain ⟨_, regs, stack, _, running, next, kept⟩ := finished
  have donePC : done.rip = encryptPC base 0x72 := next
  have doneSP : done.regs.get .rsp = encrypt4WorkTop s := stack.trans sp
  have doneData : done.regs.get .rbp = encrypt4Buffer s := (regs .rbp (Or.inr (Or.inl rfl))).trans data
  have doneLiterals : CtrLiteralsLoaded base done.mem := fun i =>
    (kept _ (literalRound i)).trans (initialLiterals i)
  obtain ⟨call, arg, mode⟩ := encrypt_inverse_call_effect base done donePC running prep.transpose
  have inverse := bitslice_access_at_call base s done (encryptInverseEntry done) r image call doneSP (arg.trans doneData) doneLiterals true mode
  refine ⟨prep, targets, access, doneEq'.symm ▸ inverse, image _ (by decide), ?_, ?_⟩
  · intro i j
    let saved := regionSlice (encryptStackRegion s) 368 48
    have apart := disjoint_subsets r.stackData (regionSlice_inside _ 368 48 r.stackValid (by change _ ≤ 424; decide))
      (fun _ h => h)
    have fit : savedOffset i + j.val < saved.bytes := by
      have := i.isLt
      have := j.isLt
      change 8 * (5 - i.val) + j.val < 48
      omega
    have away := region_byte_outside (regionSlice_valid _ 368 48 r.stackValid (by change _ ≤ 424; decide)) r.dataValid
      apart _ fit
    change 64 ≤ ((regionSlice (encryptStackRegion s) 368 48).base + BitVec.ofNat 64 (savedOffset i + j.val) - _).toNat at away
    rw [save_slice, BitVec.ofNat_add, ← BitVec.add_assoc] at away
    exact away
  · intro j
    have span := regionSlice_valid (encryptStackRegion s) 416 8 r.stackValid (by change _ ≤ 424; decide)
    have apart := disjoint_subsets r.stackData (regionSlice_inside _ 416 8 r.stackValid (by change _ ≤ 424; decide))
      (fun _ h => h)
    have away := region_byte_outside span r.dataValid apart j.val j.isLt
    change 64 ≤ ((regionSlice (encryptStackRegion s) 416 8).base + BitVec.ofNat 64 j.val - _).toNat at away
    rw [return_slice] at away
    exact away

end Crypto.AES128CTR.X86_64
