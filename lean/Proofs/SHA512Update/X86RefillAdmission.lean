import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86FreshState
import Proofs.SHA512Update.X86FullRefillUnaligned

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess RepairedUpdatePath TailCopyInput)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText
  observedDataGrants)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.SHA512Blocks.X86_64.Caller (routineFetch updateFetch)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority)

set_option maxRecDepth 8192 in
theorem refill_setup_placement {root rights s}
    (pc : s.rip = root + 176#64 + 52#64) (live : s.ms = none)
    (text : loaded update (root + 176#64) s)
    (authority : CodeAuthority update (root + 176#64) rights) : RefillSetupPlacement root rights s := by
  have frontGrant : observedDataGrants rights (refillSetup.take 3) s := by
    repeat' apply And.intro
    all_goals first | exact ⟨[], rfl, by simp⟩ | trivial
  have front : RepairedUpdateAccess (root + 176#64) rights s (refillSetup.take 3) :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 52 (refillSetup.take 3) = true by decide +kernel)
      pc text authority frontGrant (by rw [compare_room s live]; exact live)
  have prePC : (refillPrefix s).rip = root + 176#64 + 63#64 := by
    rw [refillPrefix, compare_room s live, pc, BitVec.add_assoc]
    rfl
  have preLive : (refillPrefix s).ms = none := by rw [refillPrefix, compare_room s live]; exact live
  have preText : loaded update (root + 176#64) (refillPrefix s) :=
    fragment_keepsOtherText front authority text
  have valid : PermittedAccesses rights (refillPrefix s) refillSelect [] := by
    constructor
    · rintro _ ⟨j, hj, rfl⟩
      have small : j < 4 := hj
      rw [prePC, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply authority.code
      have width : Crypto.Keccak256.byteLength update = 305 := by decide +kernel
      rw [width]
      omega
    · simp
  have code : routineFetch root .update (refillPrefix s) = some refillSelect := by
    rw [← updateFetch root]
    exact fetch_loaded preText prePC (by decide) (show decodeAt seedDecode update 63 = some refillSelect by decide +kernel)
  have selPC : (refillSelected s).rip = root + 176#64 + 67#64 := by
    change (run (refillSetup.take 4) s).rip = _
    rw [select_amount s live, pc, BitVec.add_assoc]
    rfl
  have selText : loaded update (root + 176#64) (refillSelected s) := by
    change loaded update _ (run (refillSetup.take 4) s)
    rw [select_amount s live]
    exact text
  have backGrant : observedDataGrants rights (refillSetup.drop 4) (refillSelected s) := by
    repeat' apply And.intro
    all_goals first | exact ⟨[], rfl, by simp⟩ | trivial
  exact ⟨front, .step .update code (.selectBelow .rcx .r12 4 preLive) valid (.nil _),
    fragmentPlacement_fromText (show checkedFragment seedDecode update 67 (refillSetup.drop 4) = true by decide +kernel)
      selPC selText authority backGrant (refill_effect s live).live⟩

def fillCount (s : Cpu) : Nat := (updateCountWord s &&& 127#64).toNat
def refillCount (s : Cpu) : Nat := min (updateLengthWord s).toNat (128 - fillCount s)

theorem fillCount_mod (s : Cpu) : fillCount s = (updateCountWord s).toNat % 128 :=
  Crypto.Reference.SHA512Digest.tailCount _

structure RefillEntry (base : Val) (rights : Authority) (s : Cpu) : Prop where
  path : RepairedUpdatePath base rights s (afterSkip s)
  pc : (afterSkip s).rip = base + 52#64
  live : (afterSkip s).ms = none
  text : loaded update base (afterSkip s)
  context : (afterSkip s).regs.get .rbx = s.regs.get .rdi
  source : (afterSkip s).regs.get .rbp = s.regs.get .rsi + updateOffsetWord s
  length : (afterSkip s).regs.get .r12 = updateLengthWord s
  fill : (afterSkip s).regs.get .r13 = updateCountWord s &&& 127#64
  stack : (afterSkip s).regs.get .rsp = s.regs.get .rsp - 56#64
  memory : (afterSkip s).mem = (described s).mem

theorem CallerMemory.refill_entry {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64) :
    RefillEntry base rights s := by
  have opening := caller.opening
  obtain ⟨path, view⟩ := described_replays opening
  obtain ⟨skip, pc, live, regs, memory⟩ := caller.skip_refill
  rw [if_neg active] at pc
  have text := fragment_keepsOtherText skip caller.image_authority
    (fragment_keepsOtherText opening.descriptor caller.image_authority
      (fragment_keepsOtherText opening.save caller.image_authority caller.updateCode))
  have keep (r : GPR) : (afterSkip s).regs.get r = (described s).regs.get r := congrArg (fun q : Regs => q.get r) regs
  exact ⟨path.trans (MachineSeedPath.fragment skip), pc, live, text, (keep .rbx).trans view.context,
    (keep .rbp).trans view.source, (keep .r12).trans view.length, (keep .r13).trans view.count,
    (keep .rsp).trans view.stack, memory⟩

structure RefillAdmission (base : Val) (rights : Authority) (s : Cpu) : Prop where
  entry : RefillEntry base rights s
  copy : RefillCopyPlacement (base - 176#64) rights (afterSkip s) (refillCount s)
  text : loaded update base (refillGateDone (afterSkip s) (refillCount s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem CallerMemory.refill_admission {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64) :
    RefillAdmission base rights s := by
  let t := afterSkip s
  let u := refillCopyStart t
  let n := refillCount s
  let k := fillCount s
  let dst := regionSlice (contextRegion s) (72 + k) n
  have arrived := caller.refill_entry active
  have fillPos : 0 < k := by
    by_contra! h
    have zero : k = 0 := by omega
    exact active (BitVec.eq_of_toNat_eq zero)
  have fillSmall : k < 128 := by
    change fillCount s < 128
    rw [fillCount_mod]
    exact Nat.mod_lt _ (by decide)
  have len : n ≤ message.bytes.size := by rw [← caller.payload_count]; exact Nat.min_le_left _ _
  have need : n ≤ 128 - k := Nat.min_le_right _ _
  have small : n < 128 := by omega
  have dstFits : 72 + k + n ≤ (contextRegion s).bytes := by change 72 + k + n ≤ 200; omega
  have dstValid := regionSlice_valid _ _ _ caller.contextValid dstFits
  have word (x : Val) : BitVec.ofNat 64 x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have setup : RefillResult t u := refill_effect t arrived.live
  have dest : u.regs.get .rdi = dst.base := by
    rw [setup.dest, arrived.context, arrived.fill]
    change _ = s.regs.get .rdi + BitVec.ofNat 64 (72 + k)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact congrArg (fun w => s.regs.get .rdi + 72#64 + w) (word _).symm
  have source : u.regs.get .rbp = s.regs.get .rsi + BitVec.ofNat 64 message.offset :=
    setup.source.trans (arrived.source.trans (congrArg (fun x => s.regs.get .rsi + x) caller.offsetWord))
  have count : copyAmount t = BitVec.ofNat 64 n := by
    unfold copyAmount
    rw [arrived.length, arrived.fill]
    have nowrap : (updateCountWord s &&& 127#64) ≤ 128#64 := Nat.le_of_lt fillSmall
    have room : (128#64 - (updateCountWord s &&& 127#64)).toNat = 128 - k := by
      rw [BitVec.toNat_sub_of_le nowrap]
      rfl
    change (if (updateLengthWord s).toNat < (128#64 - (updateCountWord s &&& 127#64)).toNat
      then updateLengthWord s else 128#64 - (updateCountWord s &&& 127#64)) = _
    rw [room]
    by_cases h : (updateLengthWord s).toNat < 128 - k
    · rw [if_pos h]
      change _ = BitVec.ofNat 64 (min (updateLengthWord s).toNat (128 - k))
      rw [Nat.min_eq_left (Nat.le_of_lt h)]
      exact (word _).symm
    · rw [if_neg h]
      change _ = BitVec.ofNat 64 (min (updateLengthWord s).toNat (128 - k))
      rw [Nat.min_eq_right (Nat.le_of_not_gt h), ← room]
      exact (word _).symm
  have startPC : u.rip = base + 78#64 := by rw [setup.cursor, arrived.pc, BitVec.add_assoc]; rfl
  have inSource (j : Nat) (h : j < n) :
      (descriptorRegion s extent).Contains (u.regs.get .rbp + BitVec.ofNat 64 j) := by
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller.descriptor_byte j (by omega)
  have input : TailCopyInput u n := by
    refine ⟨small, setup.live, setup.copy.trans count, ?_, ?_, ?_⟩
    · rw [startPC]; exact caller.canonicalCode 78 (by decide)
    · rw [startPC, BitVec.add_assoc]; exact caller.canonicalCode 100 (by decide)
    · intro i
      rw [dest]
      apply caller_outside_delta _ dstValid
      intro h
      exact caller.contextDescriptor _ ⟨regionSlice_inside _ _ _ caller.contextValid dstFits _ h,
        inSource i.val i.isLt⟩
  have prep : RefillSetupPlacement (base - 176#64) rights t :=
    refill_setup_placement (by simpa only [BitVec.sub_add_cancel] using arrived.pc) arrived.live
      (by simpa only [BitVec.sub_add_cancel] using arrived.text)
      (by simpa only [BitVec.sub_add_cancel] using caller.image_authority)
  have startText : loaded update base u := by
    simpa only [loaded, setup.memory] using arrived.text
  have srcRaw (j : Nat) (within : j < n) :
      canonical (u.regs.get .rbp + BitVec.ofNat 64 j) = true ∧ rights.readable (u.regs.get .rbp + BitVec.ofNat 64 j) :=
    ⟨caller.canonicalRegion _ (.inl (.inl (inSource j within))), caller.descriptorRead _ (inSource j within)⟩
  have dstRaw (j : Nat) (within : j < n) :
      canonical (u.regs.get .rdi + BitVec.ofNat 64 j) = true ∧ rights.writable (u.regs.get .rdi + BitVec.ofNat 64 j) := by
    rw [dest]
    have here := regionSlice_inside _ _ _ caller.contextValid dstFits _
      (caller_region_contains_offset _ dstValid j within)
    exact ⟨caller.canonicalRegion _ (.inr (.inl here)), caller.contextWrite _ here⟩
  have code : CopyLoopCode 78 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have loop := copy_loop_from_site input code startText
    caller.image_authority startPC srcRaw dstRaw
  let copied := refillCopyDone t n
  have can := caller.canonicalCode 211 (by decide)
  have gate := refill_gate_effect copied loop.live (by rw [show copied.rip = base + 100#64 from loop.pc, BitVec.add_assoc]; exact can)
  have noData : observedDataGrants rights refillGate copied := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have branch : RepairedUpdateAccess base rights copied refillGate :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 100 refillGate = true by decide +kernel)
      loop.pc loop.text caller.image_authority noData gate.2.2.2
  have placement : RefillCopyPlacement (base - 176#64) rights t n := by
    refine ⟨?_, arrived.live, ?_, input, ?_, ?_, ?_⟩
    · simpa only [BitVec.sub_add_cancel] using arrived.pc
    · exact prep
    · simpa only [BitVec.sub_add_cancel] using loop.placement
    · simpa only [BitVec.sub_add_cancel] using branch
    · simpa only [BitVec.sub_add_cancel] using can
  exact ⟨arrived, placement, fragment_keepsOtherText branch caller.image_authority loop.text⟩

end Crypto.SHA512Update.X86_64
