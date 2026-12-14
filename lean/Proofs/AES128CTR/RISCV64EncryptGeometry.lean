import Proofs.AES128CTR.RISCV64EncryptRegions
import Proofs.AES128CTR.RISCV64LeafGeometry
import Proofs.AES128CTR.RISCV64LiteralImage

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (savedBase caller_enter_execution)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice frame_base_end regionSlice regionSlice_valid
  regionSlice_inside disjoint_subsets)

structure Encrypt4Separation (base : BitVec 64) (s : CPU) : Prop where
  available : 432 ≤ (s.reg 2#5).toNat
  dataValid : (encryptDataRegion s).Valid
  keyValid : (encryptKeyRegion s).Valid
  stackData : (encryptStackRegion s).Disjoint (encryptDataRegion s)
  stackKey : (encryptStackRegion s).Disjoint (encryptKeyRegion s)
  keyData : (encryptKeyRegion s).Disjoint (encryptDataRegion s)
  literalsValid : (constantRegion base).Valid
  stackLiterals : (encryptStackRegion s).Disjoint (constantRegion base)
  dataLiterals : (encryptDataRegion s).Disjoint (constantRegion base)
  loaded : CtrLiteralBytes base s.mem

private theorem encrypt_saved_slice (s : CPU) :
    regionSlice (encryptStackRegion s) 320 104 = ⟨savedBase s, 104⟩ :=
  stackRegion_slice _ 432 320 104 (by decide)

private theorem encrypt_work_slice (s : CPU) : stackRegion (savedBase s) 320 = regionSlice (encryptStackRegion s) 0 320 := by
  unfold stackRegion regionSlice encryptStackRegion savedBase
  rw [BitVec.sub_sub, BitVec.add_zero]
  rfl

private theorem encrypt_direction_byte {base s} (r : Encrypt4Separation base s) (inverse : Bool) (i : Fin 8) :
    (constantRegion base).Contains (bitsliceDirectionAddress base inverse + BitVec.ofNat 64 i.val) := by
  have fit : (if inverse then 22 else 14) + i.val < (constantRegion base).bytes := by
    change _ < 30
    split <;> have := i.isLt <;> omega
  simpa only [constantRegion, bitsliceDirectionAddress, BitVec.ofNat_add, BitVec.add_assoc] using
    caller_region_contains_offset (constantRegion base) r.literalsValid _ fit

private theorem bitslice_for_encrypt {base} (s ready : CPU) (r : Encrypt4Separation base s)
    (sp : ready.reg 2#5 = savedBase s) (data : ready.reg 10#5 = encrypt4Buffer s)
    (inverse : Bool) (direction : ready.reg 11#5 = bitsliceDirectionAddress base inverse) :
    BitsliceLeafSeparation ready := by
  have full := stackRegion_valid (s.reg 2#5) 432 r.available
  have slice : stackRegion (savedBase s) 16 = regionSlice (encryptStackRegion s) 304 16 := by
    change (⟨s.reg 2#5 - 112#64 - 16#64, 16⟩ : Region) = ⟨s.reg 2#5 - 432#64 + 304#64, 16⟩
    rw [BitVec.sub_sub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have inside := regionSlice_inside _ 304 16 full (by change _ ≤ 432; decide)
  have fits : (if inverse then 22 else 14) + 8 ≤ (constantRegion base).bytes := by
    change _ ≤ 30
    split <;> omega
  apply bitslice_separation_of_regions
  · rw [sp]; have floor : (savedBase s).toNat + 112 = (s.reg 2#5).toNat := frame_base_end _ _ (by have := r.available; omega); have := r.available; omega
  · rw [data]; exact r.dataValid
  · rw [sp, data, slice]; exact disjoint_subsets r.stackData inside (fun _ h => h)
  · rw [direction, ← bitslice_direction_slice]; exact regionSlice_valid _ _ _ r.literalsValid fits
  · rw [sp, slice, direction, ← bitslice_direction_slice]
    exact disjoint_subsets r.stackLiterals inside (regionSlice_inside _ _ _ r.literalsValid fits)

private theorem encrypt_key_slot_inside {base} (s : CPU) (r : Encrypt4Separation base s) (i : Fin 11) :
    let slot := planeRegion (s.reg 10#5 + BitVec.ofNat 64 (64 * i.val))
    slot.Valid ∧ ∀ p, slot.Contains p → (encryptKeyRegion s).Contains p := by
  let slot := regionSlice (encryptKeyRegion s) (64 * i.val) 64
  have fits : 64 * i.val + 64 ≤ (encryptKeyRegion s).bytes := by have := i.isLt; change _ ≤ 704; omega
  exact ⟨regionSlice_valid _ _ _ r.keyValid fits, regionSlice_inside _ _ _ r.keyValid fits⟩

private theorem selector_cell (base : BitVec 64) (mode : Bool) (j : Fin 8)
    (literalsValid : (constantRegion base).Valid) :
    (constantRegion base).Contains (bitsliceDirectionAddress base mode + BitVec.ofNat 64 j.val) := by
  have fit : (if mode then 22 else 14) + j.val < (constantRegion base).bytes := by
    change _ < 30
    split <;> have := j.isLt <;> omega
  simpa only [constantRegion, bitsliceDirectionAddress, BitVec.ofNat_add, BitVec.add_assoc] using
    caller_region_contains_offset (constantRegion base) literalsValid _ fit

attribute [local irreducible] executeSbox mixSelected

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem encrypt_round_access_of_regions (base : BitVec 64) (s : CPU) (n : Fin 10)
    (pc : s.pc = encryptPC base 0x54) (aligned : base.toNat % 2 = 0)
    (index : encryptRoundRegister s = BitVec.ofNat 64 (n.val + 1))
    (available : 320 ≤ (s.reg 2#5).toNat)
    (dataValid : (planeRegion (encryptDataRegister s)).Valid) (keyValid : (planeRegion (encryptRoundKey s n)).Valid)
    (stackData : (stackRegion (s.reg 2#5) 320).Disjoint (planeRegion (encryptDataRegister s)))
    (stackKey : (stackRegion (s.reg 2#5) 320).Disjoint (planeRegion (encryptRoundKey s n)))
    (literalFrame : (stackRegion (s.reg 2#5) 320).Disjoint (constantRegion base))
    (literalData : (planeRegion (encryptDataRegister s)).Disjoint (constantRegion base))
    (loaded : ∀ inverse, s.mem.read64 (bitsliceDirectionAddress base inverse) = if inverse then 1#64 else 0#64)
    (literalsValid : (constantRegion base).Valid)
    (keyData : (planeRegion (encryptRoundKey s n)).Disjoint (planeRegion (encryptDataRegister s))) :
    EncryptRoundAccess s n := by
  let entry := encryptSboxEntry s
  let sub := encryptSubstituted s
  let raw := encryptMixEntry sub
  let ready := mixSelected raw
  have first := encrypt_sbox_call_effect base s pc
  have firstStack := first.registers 2#5 (Or.inl rfl)
  have subBytes := sbox_separation_of_regions entry (by rw [firstStack]; exact available)
    (by rw [first.data]; exact dataValid) (by rw [firstStack, first.data]; exact stackData)
  obtain ⟨_, _, subPC, subSP, subSaves, _⟩ := sbox_leaf_effect entry subBytes
  have afterSub : sub.pc = encryptPC base 0x5a := by
    change (executeSbox entry).pc = _
    rw [subPC, first.link, encrypt_sbox_return base aligned]
  have subStack : sub.reg 2#5 = s.reg 2#5 := subSP.trans firstStack
  have subSchedule : encryptScheduleRegister sub = encryptScheduleRegister s :=
    (subSaves 1).trans (first.registers _ (Or.inr (Or.inl rfl)))
  have subData : encryptDataRegister sub = encryptDataRegister s :=
    (subSaves 2).trans (first.registers _ (Or.inr (Or.inr (Or.inl rfl))))
  have subIndex : encryptRoundRegister sub = encryptRoundRegister s :=
    (subSaves 3).trans (first.registers _ (Or.inr (Or.inr (Or.inr rfl))))
  obtain ⟨second, key, selectorPtr⟩ := encrypt_mix_call_effect base sub n afterSub (subIndex.trans index)
  have mixSP : ready.reg 2#5 = s.reg 2#5 := (mix_selected_reg _ _ (by decide)).trans ((second.registers 2#5 (Or.inl rfl)).trans subStack)
  have mixData : ready.reg 10#5 = encryptDataRegister s := (mix_selected_reg _ _ (by decide)).trans (second.data.trans subData)
  have mixKey : ready.reg 11#5 = encryptRoundKey s n := by
    rw [mix_selected_reg _ 11#5 (by decide), show raw.reg 11#5 = _ from key, encryptRoundKey, encryptRoundKey, show sub.reg 9#5 = s.reg 9#5 from subSchedule]
  have stackValid : (stackRegion (s.reg 2#5) 320).Valid := stackRegion_valid _ _ available
  have mixRegion : stackRegion (s.reg 2#5) 112 = regionSlice (stackRegion (s.reg 2#5) 320) 208 112 := by
    symm
    exact Crypto.HMACSHA256.stackRegion_slice _ 320 208 112 (by decide)
  have smaller : ∀ p, (stackRegion (s.reg 2#5) 112).Contains p → (stackRegion (s.reg 2#5) 320).Contains p := by
    rw [mixRegion]
    exact regionSlice_inside _ _ _ stackValid (by change _ ≤ 320; decide)
  have mix := mix_separation_of_regions ready (by rw [mixSP]; omega)
    (by rw [mixData]; exact dataValid) (by rw [mixKey]; exact keyValid)
    (by rw [mixSP, mixData]; exact disjoint_subsets stackData smaller (fun _ h => h))
    (by rw [mixSP, mixKey]; exact disjoint_subsets stackKey smaller (fun _ h => h))
    (by rw [mixKey, mixData]; exact keyData)
  let mode := n.val != 9
  have read : sub.mem.read64 (bitsliceDirectionAddress base mode) = s.mem.read64 (bitsliceDirectionAddress base mode) := by
    apply read64_eq_of_cells
    intro j
    let p := bitsliceDirectionAddress base mode + BitVec.ofNat 64 j.val
    change (executeSbox entry).mem.cells p = s.mem.cells p
    have here : (constantRegion base).Contains p := selector_cell base mode j literalsValid
    have awayStack := caller_outside_delta _ stackValid p (fun hit => literalFrame p ⟨hit, here⟩)
    have awayData := caller_outside_delta _ dataValid p (fun hit => literalData p ⟨hit, here⟩)
    have stack : 320 ≤ (p - sboxStack entry).toNat := by
      rw [sboxStack, firstStack]
      exact awayStack
    have buffer : 64 ≤ (p - entry.reg 10#5).toNat := by
      rw [first.data]
      exact awayData
    exact (sbox_leaf_frame entry subBytes p stack buffer).trans
      (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) first.mem)
  have word : (if mode then 1#64 else 0#64) = encryptColumnMode n := by
    by_cases final : n.val = 9 <;> simp [mode, bne, final, encryptColumnMode]
  have selector : mixSelector raw = encryptColumnMode n := by
    have memRaw : raw.mem = sub.mem := second.mem
    have ptr : raw.reg 12#5 = bitsliceDirectionAddress base mode := selectorPtr
    calc
      mixSelector raw = sub.mem.read64 (bitsliceDirectionAddress base mode) :=
        congrArg₂ (fun (m : Crypto.RISCV64.Memory) address => m.read64 address) memRaw ptr
      _ = s.mem.read64 (bitsliceDirectionAddress base mode) := read
      _ = if mode then 1#64 else 0#64 := loaded mode
      _ = encryptColumnMode n := word
  exact ⟨subBytes, mix, selector, fun i j => ⟨plane_region_outside keyValid dataValid keyData i j,
    plane_region_outside keyValid stackValid (regions_disjoint_swap stackKey) i j⟩⟩

set_option maxRecDepth 8192 in
private theorem encrypt_prepare_access_of_regions (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0)
    (aligned : base.toNat % 2 = 0) (r : Encrypt4Separation base s) : Encrypt4PrepareAccess s := by
  let opened := encrypt4Enter s
  let ready := encryptForwardEntry opened
  let packed := encrypt4Forward s
  let initial := encrypt4FirstKey s
  obtain ⟨enterRegs, cursor, enterMem⟩ := caller_enter_execution s 0
  have prologue (r : Reg) : opened.reg r = (s.put 2#5 (savedBase s)).reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show opened.regs = _ from enterRegs]
    rfl
  have sp : opened.reg 2#5 = savedBase s := by rw [prologue, Crypto.RISCV64.reg_put]; rfl
  have data : opened.reg 11#5 = encrypt4Buffer s := by
    rw [prologue, encrypt4Buffer, Crypto.RISCV64.reg_put]
    rfl
  have key : opened.reg 10#5 = s.reg 10#5 := by rw [prologue, Crypto.RISCV64.reg_put]; rfl
  have firstPC : opened.pc = encryptPC base 0x1c := by
    rw [show opened.pc = _ from cursor, pc]
    exact encrypt_pc_plus base 0 28
  have args := encrypt_forward_call_effect base opened firstPC
  have bitslice := bitslice_for_encrypt s ready r (args.sp.trans sp) (args.buffer.trans data) false args.mode
  have direction : ready.mem.read64 (ready.reg 11#5) = 0#64 := by
    rw [args.mode, args.memory, show opened.mem = _ from enterMem]
    refine (read64_eq_of_cells _ (fun j => encrypt_saved_outside s _ ?_)).trans
      (loaded_bitslice_direction_of_bytes base s.mem r.loaded false)
    have full := stackRegion_valid (s.reg 2#5) 432 r.available
    have fits : 320 + 104 ≤ (encryptStackRegion s).bytes := by change _ ≤ 432; decide
    have here := encrypt_direction_byte r false j
    have away := caller_outside_delta (regionSlice (encryptStackRegion s) 320 104) (regionSlice_valid _ _ _ full fits) _
      (fun h => r.stackLiterals _ ⟨regionSlice_inside _ _ _ full fits _ h, here⟩)
    rw [encrypt_saved_slice s] at away
    exact away
  have run := encrypt_bitslice_call_effect opened ready (opened.reg 11#5) (opened.reg 10#5)
    (encryptPC base 0x2e) (base + BitVec.ofNat 64 bitsliceOffset) false args direction bitslice (encrypt_return_even base 0x2e aligned (by decide))
  obtain ⟨_, _, packedKey, packedData, _, _⟩ := run
  have savedKey : initial.reg 9#5 = s.reg 10#5 := by
    have shape : initial = (packed.advance 2).put 5#5 0#64 := mix_key_reset_effect packed
    rw [shape, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    exact packedKey.trans key
  have savedData : initial.reg 18#5 = encrypt4Buffer s := by
    have shape : initial = (packed.advance 2).put 5#5 0#64 := mix_key_reset_effect packed
    rw [shape, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    exact packedData.trans data
  have full := stackRegion_valid (s.reg 2#5) 432 r.available
  have saveValid : (regionSlice (encryptStackRegion s) 320 104).Valid := regionSlice_valid _ _ _ full (by change _ ≤ 432; decide)
  have workValid : (stackRegion (savedBase s) 320).Valid := by
    rw [encrypt_work_slice]
    exact regionSlice_valid _ _ _ full (by change _ ≤ 432; decide)
  have savedInside : ∀ p, (regionSlice (encryptStackRegion s) 320 104).Contains p → (encryptStackRegion s).Contains p :=
    regionSlice_inside _ _ _ full (by change _ ≤ 432; decide)
  have workInside : ∀ p, (stackRegion (savedBase s) 320).Contains p → (encryptStackRegion s).Contains p := by
    rw [encrypt_work_slice]; exact regionSlice_inside _ _ _ full (by change _ ≤ 432; decide)
  refine ⟨bitslice, direction, ?_, ?_, ?_⟩
  · unfold MixKeySeparation keyLoopKeyRegister keyLoopDataRegister
    simp only [if_true]
    rw [show (encrypt4FirstKey s).reg 9#5 = _ from savedKey, show (encrypt4FirstKey s).reg 18#5 = _ from savedData]
    intro i j
    have inside := encrypt_key_slot_inside s r 0
    have k0 : planeRegion (s.reg 10#5 + BitVec.ofNat 64 (64 * (0 : Fin 11).val)) = planeRegion (s.reg 10#5) := by simp
    rw [k0] at inside
    exact plane_region_outside inside.1 r.dataValid (disjoint_subsets r.keyData inside.2 (fun _ h => h)) i j
  · intro i j
    have away := plane_region_outside r.dataValid saveValid
      (regions_disjoint_swap (disjoint_subsets r.stackData savedInside (fun _ h => h))) i j
    rw [encrypt_saved_slice s] at away
    exact away
  · intro slot i j
    obtain ⟨valid, inside⟩ := encrypt_key_slot_inside s r slot
    have keyApart := disjoint_subsets r.keyData inside (fun _ h => h)
    have stackApart := disjoint_subsets (regions_disjoint_swap r.stackKey) inside workInside
    have frameApart := disjoint_subsets (regions_disjoint_swap r.stackKey) inside savedInside
    have saved := plane_region_outside valid saveValid frameApart i j
    rw [encrypt_saved_slice] at saved
    exact ⟨⟨plane_region_outside valid r.dataValid keyApart i j,
      plane_region_outside valid workValid stackApart i j⟩, saved⟩

attribute [local irreducible] encrypt4AtRounds runEncryptRounds encryptInverseEntry

set_option maxRecDepth 8192 in
theorem encrypt4_access_of_regions (base : BitVec 64) (s : CPU)
    (pc : s.pc = encryptPC base 0) (aligned : base.toNat % 2 = 0) (r : Encrypt4Separation base s) : Encrypt4Access s := by
  let start := encrypt4AtRounds s
  have prep := encrypt_prepare_access_of_regions base s pc aligned r
  obtain ⟨_, _, schedule, buffer, sp, first, atLoop, initialFrame⟩ := encrypt4_prepare_effect base s pc aligned prep
  have around : EncryptScheduleOutside start := by
    intro k i j
    unfold scheduleAddress
    rw [show encryptScheduleRegister start = _ from schedule]
    have outside := (prep.scheduleOutside k i j).1
    exact ⟨by rw [show encryptDataRegister start = _ from buffer]; exact outside.buffer,
      by rw [show start.reg 2#5 = _ from sp]; exact outside.stack⟩
  have full := stackRegion_valid (s.reg 2#5) 432 r.available
  have workInside : ∀ p, (stackRegion (savedBase s) 320).Contains p → (encryptStackRegion s).Contains p := by
    rw [encrypt_work_slice]; exact regionSlice_inside _ _ _ full (by change _ ≤ 432; decide)
  have available : 320 ≤ (savedBase s).toNat := by
    have noWrap : (savedBase s).toNat + 112 = (s.reg 2#5).toNat := frame_base_end _ _ (by have := r.available; omega)
    have := r.available
    omega
  have rounds : ∀ n : Nat, ∀ k : Fin 10, k.val < n → EncryptRoundAccess (runEncryptRounds start k.val) k := by
    intro n
    induction n with
    | zero => intro k impossible; omega
    | succ n ih =>
      intro k covered
      by_cases old : k.val < n
      · exact ih k old
      · have current : k.val = n := by have := k.isLt; omega
        let now := runEncryptRounds start k.val
        have progress := encrypt_round_prefix_effect base start first atLoop aligned around k.val k.isLt.le
          (fun j hj => ih j (by omega))
        obtain ⟨_, key, data, count, stack, cursor, progressFrame⟩ := progress
        have workSP : now.reg 2#5 = savedBase s := stack.trans sp
        have bufferReg : encryptDataRegister now = encrypt4Buffer s := data.trans buffer
        have loc : now.pc = encryptPC base 0x54 := by rw [show now.pc = _ from cursor, if_pos k.isLt]
        let slot : Fin 11 := ⟨k.val + 1, by have := k.isLt; omega⟩
        have ptr : encryptRoundKey now k = s.reg 10#5 + BitVec.ofNat 64 (64 * slot.val) := by
          unfold encryptRoundKey
          rw [show now.reg 9#5 = _ from key.trans schedule]
        obtain ⟨valid, inside⟩ := encrypt_key_slot_inside s r slot
        exact encrypt_round_access_of_regions base now k loc aligned count
          (by rw [workSP]; exact available) (by rw [bufferReg]; exact r.dataValid) (by rw [ptr]; exact valid)
          (by rw [workSP, bufferReg]; exact disjoint_subsets r.stackData workInside (fun _ h => h))
          (by rw [workSP, ptr]; exact disjoint_subsets r.stackKey workInside inside)
          (by rw [workSP]; exact disjoint_subsets r.stackLiterals workInside (fun _ h => h))
          (by rw [bufferReg]; exact r.dataLiterals)
          (fun direction => by
            refine (read64_eq_of_cells _ (fun j => ?_)).trans (loaded_bitslice_direction_of_bytes base s.mem r.loaded direction)
            let p := bitsliceDirectionAddress base direction + BitVec.ofNat 64 j.val
            have here := encrypt_direction_byte r direction j
            have dataApart := caller_outside_delta _ r.dataValid p (fun h => r.dataLiterals _ ⟨h, here⟩)
            have stackApart := caller_outside_delta _ (stackRegion_valid _ _ available) p
              (fun h => r.stackLiterals _ ⟨workInside p h, here⟩)
            have saveFits : 320 + 104 ≤ (encryptStackRegion s).bytes := by change _ ≤ 432; decide
            have saveApart := caller_outside_delta (regionSlice (encryptStackRegion s) 320 104) (regionSlice_valid _ _ _ full saveFits) p
              (fun h => r.stackLiterals _ ⟨regionSlice_inside _ _ _ full saveFits _ h, here⟩)
            rw [encrypt_saved_slice s] at saveApart
            have away : OutsideRound start p := by
              constructor
              · rw [show encryptDataRegister start = _ from buffer]; exact dataApart
              · rw [show start.reg 2#5 = _ from sp]; exact stackApart
            exact (progressFrame p away).trans ((initialFrame p ⟨dataApart, stackApart⟩).trans
              (encrypt_saved_outside s p saveApart)))
          r.literalsValid
          (by rw [ptr, bufferReg]; exact disjoint_subsets r.keyData inside (fun _ h => h))
  have access (k : Fin 10) := rounds 10 k k.isLt
  obtain ⟨_, _, finalData, _, finalSP, finalPC, finalFrame⟩ :=
    encrypt_rounds_effect base start first atLoop aligned access around 10 (by decide)
  let finish := encrypt4Rounds s
  have inverse := encrypt_inverse_call_effect base finish finalPC
  have back := bitslice_for_encrypt s (encryptInverseEntry finish) r (inverse.sp.trans (finalSP.trans sp))
    (inverse.buffer.trans (finalData.trans buffer)) true inverse.mode
  have direction : (encryptInverseEntry finish).mem.read64 ((encryptInverseEntry finish).reg 11#5) = 1#64 := by
    rw [inverse.mode, inverse.memory]
    refine (read64_eq_of_cells _ (fun j => ?_)).trans (loaded_bitslice_direction_of_bytes base s.mem r.loaded true)
    let p := bitsliceDirectionAddress base true + BitVec.ofNat 64 j.val
    have here := encrypt_direction_byte r true j
    have dataApart := caller_outside_delta _ r.dataValid p (fun h => r.dataLiterals _ ⟨h, here⟩)
    have stackApart := caller_outside_delta _ (stackRegion_valid _ _ available) p
      (fun h => r.stackLiterals _ ⟨workInside p h, here⟩)
    have saveFits : 320 + 104 ≤ (encryptStackRegion s).bytes := by change _ ≤ 432; decide
    have saveApart := caller_outside_delta (regionSlice (encryptStackRegion s) 320 104) (regionSlice_valid _ _ _ full saveFits) p
      (fun h => r.stackLiterals _ ⟨regionSlice_inside _ _ _ full saveFits _ h, here⟩)
    rw [encrypt_saved_slice s] at saveApart
    have away : OutsideRound start p := by
      constructor
      · rw [show encryptDataRegister start = _ from buffer]; exact dataApart
      · rw [show start.reg 2#5 = _ from sp]; exact stackApart
    have same : finish.mem.cells p = start.mem.cells p := finalFrame p away
    have prior : start.mem.cells p = (encryptSavedMemory s).cells p := initialFrame p ⟨dataApart, stackApart⟩
    exact same.trans (prior.trans (encrypt_saved_outside s p saveApart))
  refine ⟨prep, access, back, direction, ?_⟩
  intro i j
  have saveValid : (regionSlice (encryptStackRegion s) 320 104).Valid := regionSlice_valid _ _ _ full (by change _ ≤ 432; decide)
  have saveInside := regionSlice_inside _ 320 104 full (by change _ ≤ 432; decide)
  have offset := i.isLt
  have byte := j.isLt
  have away := region_byte_outside saveValid r.dataValid (disjoint_subsets r.stackData saveInside (fun _ h => h))
    (8 * i.val + j.val) (by change _ < 104; omega)
  rw [encrypt_saved_slice, BitVec.ofNat_add, ← BitVec.add_assoc] at away
  exact away

end Crypto.AES128CTR.RISCV64
