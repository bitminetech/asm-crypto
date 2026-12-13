import Proofs.HMACSHA256.ARM64EntryProfileLocal
import Proofs.HMACSHA256.ARM64KeyFullSerial
import Proofs.HMACSHA256.ARM64FinishProfileSerial
import Proofs.HMACSHA256.EntryProfileCalls

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.ARM64.CallFrame Crypto.Reference Crypto.Baseline
open KeyProfile (System armKey)
open FinishProfile (armFinish)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def profileEntryFrameBytes (fast : Bool) : Nat := finishSHALower fast + 384

def profileEntryFrame (fast : Bool) (s : Arm64.State) : Region :=
  stackRegion s.sp (profileEntryFrameBytes fast)

def profileEntryText (base : Addr) : Region := ⟨routineAddress base entry, entry.image.size⟩

def profileEntryKeyText (fast : Bool) (os : System) (base : Addr) : Region :=
  profileKeyText fast os (routineAddress base key)

def profileEntryFinishText (fast : Bool) (os : System) (base : Addr) : Region :=
  profileFinishText fast os (routineAddress base finish)

def profileEntrySHA (fast : Bool) (os : System) (base : Addr) : Addr :=
  FinishProfile.armSHATarget os fast (routineAddress base finish)

def profileEntrySHAText (fast : Bool) (os : System) (base : Addr) : Region :=
  finishSHAImage fast (profileEntrySHA fast os base)

def profileEntryLinked (fast : Bool) (os : System) (base p : Addr) : Prop :=
  (profileEntryText base).Contains p ∨ (profileEntryKeyText fast os base).Contains p ∨
    (profileEntryFinishText fast os base).Contains p ∨ (profileEntrySHAText fast os base).Contains p

theorem entry_profile_shared_sha (fast : Bool) (os : System) (base : Addr) :
    relocatedKeyTarget os fast (routineAddress base key) = profileEntrySHA fast os base := by
  cases os <;> cases fast <;> simp only [relocatedKeyTarget, profileEntrySHA, FinishProfile.armSHATarget,
    routineAddress, BitVec.add_assoc] <;> rfl

theorem entry_profile_key_sha_text (fast : Bool) (os : System) (base : Addr) :
    profileSHAText fast os (routineAddress base key) = profileEntrySHAText fast os base := by
  unfold profileSHAText profileEntrySHAText
  rw [entry_profile_shared_sha]
  cases fast <;> rfl

def profileEntryScope (fast : Bool) (os : System) (base : Addr) (s : Arm64.State)
    (keyExtent messageExtent capacity : Nat) : BorrowScope where
  shared p := profileEntryLinked fast os base p ∨ (entryKeyInput s keyExtent).Contains p ∨
    (entryMessage s messageExtent).Contains p
  exclusive p := (profileEntryFrame fast s).Contains p ∨ (entryScratch s capacity).Contains p ∨
    (entryMac s).Contains p

/-- All extents and permissions refer to the original caller state. Code and
read-only arguments can share memory. The mutable ranges are disjoint. -/
structure ProfileEntryCaller (fast : Bool) (os : System) (base : Addr) (s : Arm64.State)
    (input message : ByteList) (keyExtent messageExtent capacity : Nat) (authority : Authority) : Prop where
  pc : s.pc = routineAddress base entry
  live : s.status = .Running
  keyLayout : input.WellFormed
  keyFits : input.size ≤ keyExtent
  keySize : input.size < 2^64
  keyLength : input.bytes.size < 2^61
  keyEncoded : EncodedByteList s.mem (s.readReg64 .x0) input
  messageLayout : message.WellFormed
  messageFits : message.size ≤ messageExtent
  messageSize : message.size < 2^64
  messageLength : message.bytes.size < 2^61 - 64
  messageEncoded : EncodedByteList s.mem (s.readReg64 .x1) message
  capacityAt : s.mem.read64 (s.readReg64 .x2) = BitVec.ofNat 64 capacity
  capacityMin : 8 ≤ capacity
  capacityBound : capacity < 2^64
  aligned : s.sp.toNat % 16 = 0
  available : profileEntryFrameBytes fast ≤ s.sp.toNat
  keyAligned : (s.readReg64 .x0).toNat % 8 = 0
  messageAligned : (s.readReg64 .x1).toNat % 8 = 0
  scratchAligned : (s.readReg64 .x2).toNat % 8 = 0
  macAligned : (s.readReg64 .x3).toNat % 8 = 0
  keyValid : (entryKeyInput s keyExtent).Valid
  messageValid : (entryMessage s messageExtent).Valid
  scratchValid : (entryScratch s capacity).Valid
  macValid : (entryMac s).Valid
  entryValid : (profileEntryText base).Valid
  keyTextValid : (profileEntryKeyText fast os base).Valid
  finishTextValid : (profileEntryFinishText fast os base).Valid
  shaTextValid : (profileEntrySHAText fast os base).Valid
  stackKey : (profileEntryFrame fast s).Disjoint (entryKeyInput s keyExtent)
  stackMessage : (profileEntryFrame fast s).Disjoint (entryMessage s messageExtent)
  stackScratch : (profileEntryFrame fast s).Disjoint (entryScratch s capacity)
  stackMac : (profileEntryFrame fast s).Disjoint (entryMac s)
  stackCode : ∀ p, (profileEntryFrame fast s).Contains p → ¬profileEntryLinked fast os base p
  scratchKey : (entryScratch s capacity).Disjoint (entryKeyInput s keyExtent)
  scratchMessage : (entryScratch s capacity).Disjoint (entryMessage s messageExtent)
  scratchMac : (entryScratch s capacity).Disjoint (entryMac s)
  scratchCode : ∀ p, (entryScratch s capacity).Contains p → ¬profileEntryLinked fast os base p
  macKey : (entryMac s).Disjoint (entryKeyInput s keyExtent)
  macMessage : (entryMac s).Disjoint (entryMessage s messageExtent)
  macCode : ∀ p, (entryMac s).Contains p → ¬profileEntryLinked fast os base p
  keyRead : ∀ p, (entryKeyInput s keyExtent).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  messageRead : ∀ p, (entryMessage s messageExtent).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  scratchRead : ∀ p, (entryScratch s capacity).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  scratchWrite : ∀ p, (entryScratch s capacity).Contains p → authority.writable p ∧ s.mem.canWrite p 1 = true
  macWrite : ∀ p, (entryMac s).Contains p → authority.writable p ∧ s.mem.canWrite p 1 = true
  stackRead : ∀ p, (profileEntryFrame fast s).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  stackWrite : ∀ p, (profileEntryFrame fast s).Contains p → authority.writable p ∧ s.mem.canWrite p 1 = true
  shaRead : ∀ p, (profileEntrySHAText fast os base).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  codeExecute : ∀ p, profileEntryLinked fast os base p → authority.executable p
  loaded : (programAt entry (routineAddress base entry)).CodeLoaded s.mem
  keyLoaded : (programAt (armKey os fast) (routineAddress base key)).CodeLoaded s.mem
  finishLoaded : (programAt (armFinish os fast) (routineAddress base finish)).CodeLoaded s.mem
  shaLoaded : (finishSHAProgram fast (profileEntrySHA fast os base)).CodeLoaded s.mem

theorem profile_entry_frame_min (fast : Bool) : 160 ≤ profileEntryFrameBytes fast := by
  cases fast <;> decide

theorem profile_entry_nested (fast : Bool) (s : Arm64.State) (n : Nat)
    (fits : n ≤ profileEntryFrameBytes fast - 160) :
    stackRegion (s.sp - 160#64) n =
      regionSlice (profileEntryFrame fast s) (profileEntryFrameBytes fast - 160 - n) n := by
  unfold profileEntryFrame
  rw [stackRegion_slice _ _ _ _ (by have := profile_entry_frame_min fast; omega)]
  congr 1
  have sub : profileEntryFrameBytes fast - (profileEntryFrameBytes fast - 160 - n) = 160 + n := by
    have := profile_entry_frame_min fast
    omega
  rw [sub]
  change (⟨s.sp - 160#64 - BitVec.ofNat 64 n, n⟩ : Region) = _
  rw [BitVec.sub_sub, BitVec.ofNat_add]

theorem profile_entry_spill (fast : Bool) (s : Arm64.State) :
    entrySaved s = regionSlice (profileEntryFrame fast s) (profileEntryFrameBytes fast - 160) 96 := by
  unfold profileEntryFrame entrySaved
  rw [stackRegion_slice _ _ _ _ (by have := profile_entry_frame_min fast; omega)]
  have sub : profileEntryFrameBytes fast - (profileEntryFrameBytes fast - 160) = 160 := by
    have := profile_entry_frame_min fast
    omega
  rw [sub]

theorem profile_entry_block (fast : Bool) (s : Arm64.State) :
    (⟨s.sp - 160#64 + 96#64, 64⟩ : Region) =
      regionSlice (profileEntryFrame fast s) (profileEntryFrameBytes fast - 64) 64 := by
  have frame := profile_entry_frame_min fast
  unfold profileEntryFrame
  rw [stackRegion_slice _ _ _ _ (by omega)]
  have sub : profileEntryFrameBytes fast - (profileEntryFrameBytes fast - 64) = 64 := by omega
  rw [sub]
  change (⟨s.sp - 160#64 + 96#64, 64⟩ : Region) = ⟨s.sp - BitVec.ofNat 64 64, 64⟩
  congr 1
  bv_decide

theorem ProfileEntryCaller.frameValid {fast os base s input message ke me cap authority}
    (c : ProfileEntryCaller fast os base s input message ke me cap authority) :
    (profileEntryFrame fast s).Valid :=
  stackRegion_valid _ _ c.available

theorem ProfileEntryCaller.spillInside {fast os base s input message ke me cap authority}
    (c : ProfileEntryCaller fast os base s input message ke me cap authority)
    (p : Addr) (h : (entrySaved s).Contains p) : (profileEntryFrame fast s).Contains p := by
  rw [profile_entry_spill fast] at h
  have fits : profileEntryFrameBytes fast - 160 + 96 ≤ (profileEntryFrame fast s).bytes := by
    change _ ≤ profileEntryFrameBytes fast
    have := profile_entry_frame_min fast
    omega
  exact regionSlice_inside _ _ _ c.frameValid fits p h

theorem ProfileEntryCaller.guard {fast os base s input message ke me cap authority}
    (c : ProfileEntryCaller fast os base s input message ke me cap authority) :
    EntryGuardResources s me cap :=
  ⟨Nat.le_trans (profile_entry_frame_min fast) c.available, c.aligned, c.messageValid, c.scratchValid,
    fun p h => c.stackMessage p ⟨c.spillInside p h.1, h.2⟩,
    fun p h => c.stackScratch p ⟨c.spillInside p h.1, h.2⟩,
    fun p h => (c.scratchRead p h).2, fun p h => (c.messageRead p h).2,
    fun p h => (c.stackWrite p (c.spillInside p h)).2⟩

end Crypto.HMACSHA256.ARM64
