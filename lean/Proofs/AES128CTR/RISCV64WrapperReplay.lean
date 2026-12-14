import Proofs.AES128CTR.RISCV64WrapperSuccessReplay
import Proofs.AES128CTR.RISCV64WrapperSetupData
import Proofs.AES128CTR.RISCV64ExpandRegions
import Proofs.AES128CTR.RISCV64CtrRegions

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Reference (AES128Key aes128Expand)
open Crypto.ChaCha20 (atByte)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned regionSlice regionSlice_valid regionSlice_inside frame_base_end)

def wrapperXorBudget (s : CPU) : Nat :=
  79 + (344 + encrypt4Budget) * ctrBatches (ctrXorStart (wrapperReady s))

def wrapperAllocation (s : CPU) : Region := stackRegion (s.reg 2#5) 1488

structure WrapperExpandRegions (base : BitVec 64) (s : CPU) : Prop where
  available : 1488 ≤ (s.reg 2#5).toNat
  aligned : (s.reg 2#5).toNat % 16 = 0
  stackRead : ∀ p, (wrapperAllocation s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (wrapperAllocation s).Contains p → s.mem.canWrite p 1 = true
  keyValid : (expandInputRegion s).Valid
  keyAligned : (s.reg 10#5).toNat % 8 = 0
  keyRead : ∀ p, (expandInputRegion s).Contains p → s.mem.canRead p 1 = true
  constValid : (constantRegion base).Valid
  constAligned : (constantRegion base).base.toNat % 8 = 2
  constRead : ∀ p, (constantRegion base).Contains p → s.mem.canRead p 1 = true

structure WrapperXorRegions (s : CPU) (inputExtent : Nat) : Prop where
  counterValid : (ctrCounterRegion s).Valid
  counterRead : ∀ p, (ctrCounterRegion s).Contains p → s.mem.canRead p 1 = true
  sourceAligned : (wrapperSource s).toNat % 8 = 0
  inputPayload : (s.mem.read64 (s.reg 12#5 + 8#64)).toNat + (wrapperInputCount s).toNat ≤ inputExtent

attribute [local irreducible] wrapperExpandEntry wrapperGuard executeExpand wrapperReady wrapperExpanded executeCtrXor

set_option maxRecDepth 8192 in
private theorem wrapper_expand_native (base : BitVec 64) (s : CPU) (key : AES128Key)
    (pc : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat) (access : WrapperExpandAccess s)
    (regions : WrapperExpandRegions base s) {events : List (List Access)}
    (front : CtrNativeRun base s events (wrapperExpandEntry (wrapperGuard s)))
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = key[i].toBitVec)
    (code : CtrCodeLoaded base (wrapperExpandEntry (wrapperGuard s)).mem)
    (entry : CodeExecutable base (wrapperExpandEntry (wrapperGuard s))) :
    CtrNativeRun base (wrapperExpandEntry (wrapperGuard s)) (expandEvents (wrapperExpandEntry (wrapperGuard s))) (wrapperExpanded s) ∧
      (expandEvents (wrapperExpandEntry (wrapperGuard s))).length ≤ expandBudget := by
  have exam := wrapper_guard_effect base s pc access.header
  have leaf := access.leaf
  unfold wrapperExpanded
  generalize wrapperGuard s = guarded at exam leaf front code entry ⊢
  obtain ⟨guard, branch⟩ := exam
  have atCall : guarded.pc = wrapperPC base 0x58 := by rw [branch, if_neg (Nat.not_lt_of_le room)]
  have args := wrapper_expand_call_effect base guarded atCall
  generalize wrapperExpandEntry guarded = call at args leaf front code entry ⊢
  have input : call.reg 10#5 = s.reg 10#5 := by
    rw [args]
    simpa (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put] using guard.key
  have memory : call.mem = wrapperSavedMemory s := by rw [args]; exact guard.memory
  have keyBytes (i : Fin 16) : call.mem.read8 (call.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec := by
    rw [input, memory]
    exact (read8_of_cell _ (writeWords_outside _ _ _ _ _ (access.keyOutsideSaved i))).trans (encoded i)
  have stack : call.reg 2#5 = wrapperStack s := by
    rw [args]
    simpa (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put] using guard.stack
  have output : call.reg 11#5 = wrapperStack s := by
    rw [args]
    simpa (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put] using guard.stack
  have callFloor : expandStackRegion call = regionSlice (wrapperAllocation s) 0 672 := by
    unfold expandStackRegion
    rw [stack]
    unfold wrapperStack Crypto.Poly1305.RISCV64.reservedStack wrapperAllocation stackRegion regionSlice
    congr 1
    rw [BitVec.sub_sub, BitVec.add_zero]
    rfl
  have keyRegion : expandInputRegion call = expandInputRegion s := by unfold expandInputRegion; rw [input]
  have scheduleRegion : expandScheduleRegion call = regionSlice (wrapperAllocation s) 672 704 := by
    unfold expandScheduleRegion
    rw [output, wrapperAllocation, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have valid : (wrapperAllocation s).Valid := stackRegion_valid _ _ regions.available
  have wrapperAvailable : 816 ≤ (s.reg 2#5).toNat := by have := regions.available; omega
  have noWrap := frame_base_end (s.reg 2#5) 816 wrapperAvailable
  have noWrap' : (wrapperStack s).toNat + 816 = (s.reg 2#5).toNat := noWrap
  have alignedStack : (wrapperStack s).toNat % 16 = 0 :=
    stackRegion_aligned _ _ regions.aligned (by decide) wrapperAvailable
  have grants : ExpandRegions base call := by
    refine ⟨?_, by rw [stack]; exact alignedStack, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, regions.constValid, regions.constAligned, ?_⟩
    · rw [stack]; have := regions.available; omega
    · intro p included
      rw [callFloor] at included
      exact front.keeps_read p 1 (regions.stackRead p (regionSlice_inside _ _ _ valid (by simp [wrapperAllocation, stackRegion]) _ included))
    · intro p included
      rw [callFloor] at included
      exact front.keeps_write_byte p (regions.stackWrite p (regionSlice_inside _ _ _ valid (by simp [wrapperAllocation, stackRegion]) _ included))
    · rw [keyRegion]; exact regions.keyValid
    · rw [input]; exact regions.keyAligned
    · intro p included
      rw [keyRegion] at included
      exact front.keeps_read p 1 (regions.keyRead p included)
    · rw [scheduleRegion]; exact regionSlice_valid _ _ _ valid (by simp [wrapperAllocation, stackRegion])
    · rw [output]; omega
    · intro p included
      rw [scheduleRegion] at included
      exact front.keeps_read p 1 (regions.stackRead p (regionSlice_inside _ _ _ valid (by simp [wrapperAllocation, stackRegion]) _ included))
    · intro p included
      rw [scheduleRegion] at included
      exact front.keeps_write_byte p (regions.stackWrite p (regionSlice_inside _ _ _ valid (by simp [wrapperAllocation, stackRegion]) _ included))
    · intro p included
      exact front.keeps_read p 1 (regions.constRead p included)
  exact expand_leaf_observed base call key (congrArg CPU.pc args) aligned leaf (expand_permissions_of_regions base call grants) keyBytes code entry

set_option maxRecDepth 8192 in
private theorem xor_call_native (base : BitVec 64) (s called : CPU) (key : AES128Key) (input : ByteArray)
    (aligned : base.toNat % 2 = 0) (pc : called.pc = ctrXorPC base 0) (link : called.reg 1#5 = wrapperPC base 0x80)
    (stack : called.reg 2#5 = wrapperStack s) (length : input.size = (called.reg 14#5).toNat)
    (encoded : ∀ i (h : i < input.size), called.mem.read8 (atByte (called.reg 12#5) i) = input[i].toBitVec)
    (access : CtrXorLeafAccess called (aes128Expand key)) (regions : CtrXorRegions base called)
    (code : CtrCodeLoaded base called.mem) (entry : CodeExecutable base called) :
    CtrNativeRun base called (ctrXorEvents called) (executeCtrXor called) ∧
      (ctrXorEvents called).length ≤ 79 + (344 + encrypt4Budget) * ctrBatches (ctrXorStart called) ∧
      (executeCtrXor called).pc = wrapperPC base 0x80 ∧ (executeCtrXor called).reg 2#5 = wrapperStack s := by
  have returnAligned : (called.reg 1#5).toNat % 2 = 0 := by rw [link]; exact wrapper_pc_even base _ aligned (by decide)
  have grants := ctr_xor_access_of_regions base called (aes128Expand key) pc aligned access regions
  have cipher := ctr_cipher_for_batches_of_regions base called (aes128Expand key) pc aligned access regions
  obtain ⟨native, bound, effect⟩ := ctr_xor_observed base called (aes128Expand key) input encrypt4Budget
    pc aligned returnAligned code entry length encoded grants cipher
  exact ⟨native, bound, effect.link.trans link, effect.stack.trans stack⟩

set_option maxRecDepth 8192 in
private theorem xor_regions_of_wrapper (base : BitVec 64) (s expanded called : CPU) (key : AES128Key)
    {inputExtent outputExtent : Nat} (r : WrapperEntryRegions s inputExtent outputExtent)
    (expansion : WrapperExpandRegions base s) (xor : WrapperXorRegions s inputExtent)
    (outputExtentValid : (wrapperOutputCapacity s).toNat ≤ outputExtent)
    (outputWrite : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → s.mem.canWrite p 1 = true)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (setup : WrapperReadyEffect base s expanded called key) {events} (front : CtrNativeRun base s events called) :
    CtrXorRegions base called := by
  let offset := (s.mem.read64 (s.reg 12#5 + 8#64)).toNat
  let size := (wrapperInputCount s).toNat
  have available : 816 ≤ (s.reg 2#5).toNat := r.stackAvailable
  have noWrap : (wrapperStack s).toNat + 816 = (s.reg 2#5).toNat := frame_base_end _ _ available
  have aligned : (wrapperStack s).toNat % 16 = 0 := stackRegion_aligned _ _ r.stackAligned (by decide) available
  have stack : ctrStackRegion called = regionSlice (wrapperAllocation s) 64 608 := by
    unfold ctrStackRegion wrapperStack Crypto.Poly1305.RISCV64.reservedStack wrapperAllocation stackRegion regionSlice at *
    have position : called.reg 2#5 = s.reg 2#5 - 816#64 := setup.stack
    rw [position]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have counter : ctrCounterRegion called = ctrCounterRegion s := by unfold ctrCounterRegion; rw [setup.counter]
  have keys : ctrKeyRegion called = regionSlice (wrapperAllocation s) 672 704 := by
    unfold ctrKeyRegion
    rw [setup.schedulePtr, wrapperAllocation, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have source : ctrSourceRegion called = regionSlice (wrapperInputRegion s inputExtent) offset size := by
    unfold ctrSourceRegion regionSlice wrapperInputRegion
    rw [setup.count, setup.source, wrapperSource]
    change _ = (⟨s.reg 12#5 + BitVec.ofNat 64 offset, size⟩ : Region)
    rw [show BitVec.ofNat 64 offset = s.mem.read64 (s.reg 12#5 + 8#64) from BitVec.ofNat_toNat 64 _, BitVec.add_comm]
  have target : ctrTargetRegion called = regionSlice (wrapperOutputRegion s outputExtent) 24 size := by
    unfold ctrTargetRegion regionSlice wrapperOutputRegion
    rw [setup.count, setup.target, wrapperTarget]
  have fits : 24 + size ≤ outputExtent := le_trans room outputExtentValid
  have stackValid : (wrapperAllocation s).Valid := stackRegion_valid _ _ expansion.available
  refine ⟨by rw [setup.stack]; have := expansion.available; omega, by rw [setup.stack]; exact aligned,
    ?_, ?_, ?_, by rw [setup.schedulePtr]; omega, ?_, ?_, ?_, ?_, by rw [setup.source]; exact xor.sourceAligned, ?_, ?_, ?_, ?_, ?_⟩
  · intro p member; rw [stack] at member
    exact front.keeps_read p 1 (expansion.stackRead p (regionSlice_inside _ _ _ stackValid (by simp [wrapperAllocation, stackRegion]) p member))
  · intro p member; rw [stack] at member
    exact front.keeps_write_byte p (expansion.stackWrite p (regionSlice_inside _ _ _ stackValid (by simp [wrapperAllocation, stackRegion]) p member))
  · rw [keys]; exact regionSlice_valid _ _ _ stackValid (by simp [wrapperAllocation, stackRegion])
  · intro p member; rw [keys] at member
    exact front.keeps_read p 1 (expansion.stackRead p (regionSlice_inside _ _ _ stackValid (by simp [wrapperAllocation, stackRegion]) p member))
  · rw [counter]; exact xor.counterValid
  · intro p member; rw [counter] at member; exact front.keeps_read p 1 (xor.counterRead p member)
  · rw [source]; exact regionSlice_valid _ _ _ r.inputValid xor.inputPayload
  · intro p member; rw [source] at member
    exact front.keeps_read p 1 (r.inputRead p (regionSlice_inside _ _ _ r.inputValid xor.inputPayload p member))
  · rw [target]; exact regionSlice_valid _ _ _ r.outputValid fits
  · rw [setup.target, wrapperTarget, BitVec.toNat_add]
    have := r.outputAligned
    change ((s.reg 13#5).toNat + 24) % (2 ^ 64) % 8 = 0
    omega
  · intro p member; rw [target] at member
    exact front.keeps_write_byte p (outputWrite p (regionSlice_inside _ _ _ r.outputValid fits p member))
  · intro inverse
    exact front.permitted_after _
      (bitslice_direction_permitted base s expansion.constValid expansion.constAligned expansion.constRead inverse)

set_option maxRecDepth 8192 in
theorem wrapper_success_replay_of_regions (base : BitVec 64) (s : CPU) (key : AES128Key) (input : ByteArray)
    {inputExtent outputExtent : Nat} (regions : WrapperEntryRegions s inputExtent outputExtent)
    (expansion : WrapperExpandRegions base s)
    (outputExtentValid : (wrapperOutputCapacity s).toNat ≤ outputExtent)
    (outputWrite : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → s.mem.canWrite p 1 = true)
    (pc : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0) (link : (s.reg 1#5).toNat % 2 = 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (length : input.size = (wrapperInputCount s).toNat)
    (encodedKey : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = key[i].toBitVec)
    (encodedInput : ∀ (i : Nat) (hi : i < input.size), s.mem.read8 (atByte (wrapperSource s) i) = input[i].toBitVec)
    (access : WrapperSuccessAccess s key) (xor : WrapperXorRegions s inputExtent) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (wrapperSuccessEvents s) (executeCtrSuccess s) ∧
      (wrapperSuccessEvents s).length ≤ 55 + expandBudget + wrapperXorBudget s ∧ WrapperSuccessResult s (executeCtrSuccess s) key input := by
  let called := wrapperReady s
  have setup := wrapper_ready_effect base s key pc aligned room access.setup encodedKey
  have readyLength : input.size = (called.reg 14#5).toNat := length.trans (congrArg BitVec.toNat setup.count).symm
  have expanded := wrapper_expand_effect base s key pc aligned room access.setup.expand encodedKey
  have keyData (events : List (List Access)) (prefixRun : CtrNativeRun base s events (wrapperExpanded s)) :
      DataGrants (wrapperHeaderCode ++ wrapperXorArguments ++ [wrapperXorCall]) (wrapperExpanded s) := by
    have fields : 24 ≤ outputExtent := by omega
    have offset := word_region_read s (wrapperInputRegion s inputExtent) regions.inputValid regions.inputRead 8
      (by change 16 ≤ inputExtent; have := regions.inputHeader; omega) regions.inputAligned (by decide)
    have write8 := word_region_write s (wrapperOutputRegion s outputExtent) regions.outputValid outputWrite 8
      (by change 16 ≤ outputExtent; omega) regions.outputAligned (by decide)
    have write16 := word_region_write s (wrapperOutputRegion s outputExtent) regions.outputValid outputWrite 16
      (by change 24 ≤ outputExtent; exact fields) regions.outputAligned (by decide)
    apply wrapper_setup_data
    · rw [expanded.input]; exact prefixRun.permitted_after _ offset
    · rw [expanded.target]; exact prefixRun.permitted_after _ write8
    · rw [expanded.target]; exact prefixRun.permitted_after _ write16
  have argument (i : Nat) (inside : i < input.size) : called.mem.read8 (atByte (called.reg 12#5) i) = input[i].toBitVec := by
    rw [setup.source]
    obtain ⟨outside, frame⟩ := access.sourceOutside i (by rwa [← length])
    have unchanged := (setup.frame _ outside).trans (writeWords_outside _ _ _ _ _ frame)
    exact (read8_of_cell _ unchanged).trans (encodedInput i inside)
  have tested : (called.reg 1#5).toNat % 2 = 0 := by rw [setup.link]; exact wrapper_pc_even base _ aligned (by decide)
  have effect := ctr_xor_leaf_effect base called (aes128Expand key) input setup.pc aligned tested readyLength argument access.helper
  have callee : WrapperCalleeRuns base s expandBudget (wrapperXorBudget s) := by
    refine ⟨(fun _ run => wrapper_expand_native base s key pc aligned room access.setup.expand expansion run encodedKey),
      ?_, effect.link.trans setup.link, effect.stack.trans setup.stack⟩
    intro events prefixRun loaded executable
    have helperRegions := xor_regions_of_wrapper base s (wrapperExpanded s) called key regions expansion xor
      outputExtentValid outputWrite room setup prefixRun
    obtain ⟨run, bound, _, _⟩ := xor_call_native base s called key input aligned setup.pc setup.link setup.stack
      readyLength argument access.helper helperRegions loaded executable
    exact ⟨run, bound⟩
  exact wrapper_success_observed base s key input regions pc aligned link room length encodedKey encodedInput
    access code entry keyData callee

end Crypto.AES128CTR.RISCV64
