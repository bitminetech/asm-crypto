import Proofs.AES128CTR.X86WrapperCallees
import Proofs.AES128CTR.X86CtrFrameRegions

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.Reference (AES128Key aes128Expand)
open Crypto.ChaCha20 (atByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (Readable Writable DataPermitted callerStack move move_effect)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

def wrapperAllocation (s : Cpu) : Region := ⟨wrapperStack s - 664#64, 1432⟩

structure WrapperSuccessRegions (base : Val) (a : Authority) (s : Cpu) (inputExtent outputExtent : Nat) : Prop where
  entry : WrapperEntryRegions a s inputExtent outputExtent
  stackValid : (wrapperAllocation s).Valid
  stackRead : ∀ p, (wrapperAllocation s).Contains p → Readable a p
  stackWrite : ∀ p, (wrapperAllocation s).Contains p → Writable a p
  keyValid : (expandKeyRegion s).Valid
  keyRead : ∀ p, (expandKeyRegion s).Contains p → Readable a p
  ctrCounterValid : (ctrCounterRegion s).Valid
  ctrCounterRead : ∀ p, (ctrCounterRegion s).Contains p → Readable a p
  inputPayload : (s.mem.readSize .q (s.regs.get .rdx + 8#64)).toNat + (wrapperInputCount s).toNat ≤ inputExtent
  outputCapacity : (wrapperOutputCapacity s).toNat ≤ outputExtent
  outputWrite : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → Writable a p
  literals : CtrLiteralsAuthority base a

private theorem call_slot (s : Cpu) :
    wrapperStack s - 8#64 = (wrapperAllocation s).base + BitVec.ofNat 64 656 := by
  simp [wrapperAllocation, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem call_data (base : Val) (a : Authority) (s : Cpu) {inputExtent outputExtent : Nat}
    (r : WrapperSuccessRegions base a s inputExtent outputExtent) :
    DataPermitted a ⟨true, wrapperStack s - 8#64, 8⟩ := by
  rw [call_slot]
  exact data_write_of_region a _ r.stackValid r.stackWrite 656 8 (by change 656 + 8 ≤ 1432; decide)

private theorem expand_call_permissions (base : Val) (a : Authority) (s : Cpu)
    {inputExtent outputExtent : Nat} (r : WrapperSuccessRegions base a s inputExtent outputExtent)
    (live : (wrapperGuard s).ms = none) (sp : (wrapperGuard s).regs.get .rsp = wrapperStack s) :
    DataGrants a (wrapperExpandArgs ++ [wrapperExpandCall]) (wrapperGuard s) := by
  let guarded := wrapperGuard s
  have args : execute wrapperExpandArgs guarded =
      { guarded with
        regs := (guarded.regs.set .rdi (guarded.regs.get .rbx)).set .rsi (guarded.regs.get .rsp)
        rip := guarded.rip + 6#64 } := by
    simp only [wrapperExpandArgs, execute, List.foldl_cons, List.foldl_nil]
    rw [move_effect _ _ _ live, move_effect _ _ _ (by exact live)]
    simp (config := {decide := true}) only [Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd]
    rfl
  exact direct_call_data a guarded wrapperExpandArgs 0x49f#64 (by rw [args]; exact live)
    (by decide +kernel) (by decide +kernel)
    (by rw [args]; simp (config := {decide := true}) only [Regs.get_set_ne])
    (by rw [show guarded.regs.get .rsp = wrapperStack s from sp]; exact call_data base a s r)

private theorem expand_regions_of_wrapper (base : Val) (a : Authority) (s : Cpu)
    {inputExtent outputExtent : Nat} (r : WrapperSuccessRegions base a s inputExtent outputExtent)
    (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (access : WrapperExpandAccess base s) :
    ExpandRegions a (wrapperExpandEntry (wrapperGuard s)) := by
  let guarded := wrapperGuard s
  let ready := wrapperExpandEntry guarded
  obtain ⟨guard, branch⟩ := wrapper_guard_effect base s live pc access.header access.failure
  have atExpand : guarded.rip = wrapperPC base 0x36 := by rw [branch, if_neg (Nat.not_lt_of_le room)]
  have args := wrapper_expand_call_effect base guarded guard.live atExpand access.expansion
  have sp : ready.regs.get .rsp = wrapperStack s - 8#64 := by
    rw [show ready = _ from args, Regs.get_set_same, guard.stack]
  have input : ready.regs.get .rdi = s.regs.get .rdi := by
    rw [show ready = _ from args]
    simpa (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same] using guard.key
  have output : ready.regs.get .rsi = wrapperStack s := by
    rw [show ready = _ from args]
    simpa (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same] using guard.stack
  have stackRegion : expandStackRegion ready = regionSlice (wrapperAllocation s) 0 664 := by
    unfold expandStackRegion expandStack callerStack regionSlice wrapperAllocation
    rw [sp]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have scheduleRegion : expandScheduleRegion ready = regionSlice (wrapperAllocation s) 664 704 := by
    unfold expandScheduleRegion regionSlice wrapperAllocation
    rw [output, show BitVec.ofNat 64 664 = 664#64 from rfl, BitVec.sub_add_cancel]
  have keyRegion : expandKeyRegion ready = expandKeyRegion s := by unfold expandKeyRegion; rw [input]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stackRegion]; exact regionSlice_valid _ _ _ r.stackValid (by simp [wrapperAllocation])
  · rw [keyRegion]; exact r.keyValid
  · rw [scheduleRegion]; exact regionSlice_valid _ _ _ r.stackValid (by simp [wrapperAllocation])
  · intro p inside; rw [stackRegion] at inside
    exact r.stackRead p (regionSlice_inside _ _ _ r.stackValid (by simp [wrapperAllocation]) p inside)
  · intro p inside
    have within := expand_scratch_inside ready p inside
    rw [stackRegion] at within
    exact r.stackWrite p (regionSlice_inside _ _ _ r.stackValid (by simp [wrapperAllocation]) p within)
  · intro p inside; rw [keyRegion] at inside
    exact r.keyRead p inside
  · intro p inside; rw [scheduleRegion] at inside
    exact r.stackRead p (regionSlice_inside _ _ _ r.stackValid (by simp [wrapperAllocation]) p inside)
  · intro p inside; rw [scheduleRegion] at inside
    exact r.stackWrite p (regionSlice_inside _ _ _ r.stackValid (by simp [wrapperAllocation]) p inside)

private theorem wrapper_header_permissions (base : Val) (a : Authority) (s expanded : Cpu) (key : AES128Key)
    {inputExtent outputExtent : Nat} (r : WrapperSuccessRegions base a s inputExtent outputExtent)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (after : WrapperExpandedResult base s expanded key) :
    DataGrants a (wrapperHeaderCode ++ wrapperXorArgs ++ [wrapperXorCall]) expanded := by
  have outputSize : 24 ≤ outputExtent := by have := r.outputCapacity; omega
  have inputSize : 24 ≤ inputExtent := r.entry.inputHeader
  apply wrapper_setup_data a expanded after.live
  · rw [after.target]
    exact data_write_of_region a _ r.entry.outputValid r.outputWrite 8 8 (by change _ ≤ outputExtent; omega)
  · rw [after.target]
    exact data_write_of_region a _ r.entry.outputValid r.outputWrite 16 8 (by change _ ≤ outputExtent; omega)
  · rw [after.input]
    exact data_read_of_region a _ r.entry.inputValid r.entry.inputRead 8 8 (by change _ ≤ inputExtent; omega)
  · rw [after.stack]
    exact call_data base a s r

set_option maxRecDepth 8192 in
private theorem xor_regions_of_wrapper (base : Val) (a : Authority) (s expanded called : Cpu) (key : AES128Key)
    {inputExtent outputExtent : Nat} (r : WrapperSuccessRegions base a s inputExtent outputExtent)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (setup : WrapperReadyEffect base s expanded called key) :
    CtrXorRegions a called := by
  let offset := (s.mem.readSize .q (s.regs.get .rdx + 8#64)).toNat
  let size := (wrapperInputCount s).toNat
  have stack : ctrStackAllocation called = regionSlice (wrapperAllocation s) 112 552 := by
    unfold ctrStackAllocation ctrXorStack callerStack regionSlice wrapperAllocation
    rw [setup.stack]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have counter : ctrCounterRegion called = ctrCounterRegion s := by unfold ctrCounterRegion; rw [setup.counter]
  have keys : ctrScheduleRegion called = regionSlice (wrapperAllocation s) 664 704 := by
    unfold ctrScheduleRegion regionSlice wrapperAllocation
    rw [setup.schedulePtr, show BitVec.ofNat 64 664 = 664#64 from rfl, BitVec.sub_add_cancel]
  have source : ctrSourceRegion called = regionSlice (wrapperInputRegion s inputExtent) offset size := by
    unfold ctrSourceRegion regionSlice wrapperInputRegion
    rw [setup.length, setup.source, wrapperSource]
    have byte : BitVec.ofNat 64 offset = s.mem.readSize .q (s.regs.get .rdx + 8#64) :=
      BitVec.ofNat_toNat 64 _
    rw [byte]
  have target : ctrTargetRegion called = regionSlice (wrapperOutputRegion s outputExtent) 24 size := by
    unfold ctrTargetRegion regionSlice wrapperOutputRegion
    rw [setup.length, setup.target, wrapperTarget]
  have fits : 24 + size ≤ outputExtent := le_trans room r.outputCapacity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stack]; exact regionSlice_valid _ _ _ r.stackValid (by simp [wrapperAllocation])
  · intro p member; rw [stack] at member
    exact r.stackRead p (regionSlice_inside _ _ _ r.stackValid (by simp [wrapperAllocation]) p member)
  · intro p member; rw [stack] at member
    exact r.stackWrite p (regionSlice_inside _ _ _ r.stackValid (by simp [wrapperAllocation]) p member)
  · rw [counter]; exact r.ctrCounterValid
  · intro p member; rw [counter] at member; exact r.ctrCounterRead p member
  · rw [keys]; exact regionSlice_valid _ _ _ r.stackValid (by simp [wrapperAllocation])
  · intro p member; rw [keys] at member
    exact r.stackRead p (regionSlice_inside _ _ _ r.stackValid (by simp [wrapperAllocation]) p member)
  · rw [source]; exact regionSlice_valid _ _ _ r.entry.inputValid r.inputPayload
  · intro p member; rw [source] at member
    exact r.entry.inputRead p (regionSlice_inside _ _ _ r.entry.inputValid r.inputPayload p member)
  · rw [target]; exact regionSlice_valid _ _ _ r.entry.outputValid fits
  · intro p member; rw [target] at member
    exact r.outputWrite p (regionSlice_inside _ _ _ r.entry.outputValid fits p member)

attribute [local irreducible] wrapperReady wrapperExpanded ctrXorStart

set_option maxRecDepth 8192 in
private theorem wrapper_xor_access_of_regions (base : Val) (a : Authority) (s expanded called : Cpu) (key : AES128Key)
    {inputExtent outputExtent : Nat} (r : WrapperSuccessRegions base a s inputExtent outputExtent)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (setup : WrapperReadyEffect base s expanded called key)
    (access : CtrXorLeafAccess base called .full (aes128Expand key)) :
    CtrXorReplayAccess base a called .full (aes128Expand key) ∧
      (∀ i < ctrBatches (ctrXorStart called),
        Encrypt4Permissions base a (ctrEncryptEntry (ctrStaged (runCtrBatches (ctrXorStart called) .full i) .full))) := by
  have regions := xor_regions_of_wrapper base a s expanded called key r room setup
  exact ⟨ctr_xor_access_of_regions base a called .full (aes128Expand key) setup.live setup.pc setup.mode access regions,
    fun i h => encrypt_permissions_of_regions _ _ _
      (ctr_batches_regions base a called .full (aes128Expand key) setup.live setup.pc setup.mode access regions i h).2 r.literals⟩

set_option maxRecDepth 8192 in
theorem wrapper_success_replay_of_regions (base : Val) (s : Cpu) (a : Authority) (key : AES128Key) (input : ByteArray)
    {inputExtent outputExtent : Nat} (r : WrapperSuccessRegions base a s inputExtent outputExtent)
    (live : s.ms = none) (pc : s.rip = wrapperPC base 0) (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat) (length : input.size = (wrapperInputCount s).toNat)
    (encodedKey : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = key[i].toBitVec)
    (encodedInput : ∀ (i : Nat) (hi : i < input.size), s.mem.read (atByte (wrapperSource s) i) = input[i].toBitVec)
    (access : WrapperSuccessAccess base s key) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (wrapperSuccessEvents s) (executeCtrSuccess s) ∧
      (wrapperSuccessEvents s).length ≤ 40 + expandBudget + wrapperXorBudget s ∧ WrapperSuccessResult s (executeCtrSuccess s) key input := by
  obtain ⟨guard, _⟩ := wrapper_guard_effect base s live pc access.setup.expand.header access.setup.expand.failure
  have expanded := wrapper_expand_effect base s key live pc room access.setup.expand encodedKey
  have expandedRegions := expand_regions_of_wrapper base a s r live pc room access.setup.expand
  have setup := wrapper_ready_effect base s key live pc room access.setup encodedKey
  obtain ⟨xor, cipher⟩ := wrapper_xor_access_of_regions base a s (wrapperExpanded s) (wrapperReady s) key r room setup access.helper
  refine wrapper_success_replayed base s a key input r.entry live pc link room length encodedKey encodedInput ?_ code entry
  exact ⟨access, expand_permissions_of_regions _ _ _ expandedRegions r.literals, xor,
    cipher,
    expand_call_permissions base a s r guard.live guard.stack,
    wrapper_header_permissions base a s (wrapperExpanded s) key r room expanded⟩

end Crypto.AES128CTR.X86_64
