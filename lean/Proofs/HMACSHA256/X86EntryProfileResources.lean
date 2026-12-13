import Proofs.HMACSHA256.X86EntryResources
import Proofs.HMACSHA256.X86FinishProfileResources
import Proofs.HMACSHA256.X86KeyFullSerial
import Proofs.HMACSHA256.EntryProfileCalls

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference
open Crypto.Baseline (Authority Region BorrowScope)
open KeyProfile (System)

def profileEntryFrameBytes (fast : Bool) : Nat := finishSHAFrameBytes fast + 320

def profileEntryWorkspace (fast : Bool) (s : Cpu) : Region :=
  stackRegion (s.regs.get .rsp) (profileEntryFrameBytes fast)

def profileEntrySHA (fast : Bool) (os : System) (base : Val) : Val :=
  FinishProfile.x86SHATarget os fast (routineAddress base finish)

def profileEntryKeyText (fast : Bool) (os : System) (base : Val) : Region :=
  profileKeyText fast os (routineAddress base key)

def profileEntryFinishText (fast : Bool) (os : System) (base : Val) : Region :=
  profileFinishText fast os (routineAddress base finish)

def profileEntrySHAText (fast : Bool) (os : System) (base : Val) : Region :=
  finishSHAImage fast (profileEntrySHA fast os base)

def ProfileEntryImages (fast : Bool) (os : System) (base : Val) (p : Val) : Prop :=
  (entryImage base).Contains p ∨ (profileEntryKeyText fast os base).Contains p ∨
    (profileEntryFinishText fast os base).Contains p ∨ (profileEntrySHAText fast os base).Contains p

structure ProfileEntryCaller (fast : Bool) (os : System) (base : Val) (s : Cpu) (input message : ByteList)
    (keyExtent messageExtent capacity : Nat) (authority : Authority) : Prop where
  keyLayout : input.WellFormed
  messageLayout : message.WellFormed
  keyFits : input.size ≤ keyExtent
  messageFits : message.size ≤ messageExtent
  keySize : input.size < 2 ^ 64
  messageSize : message.size < 2 ^ 64
  keyLength : input.bytes.size < 2 ^ 61
  messageLength : message.bytes.size < 2 ^ 61 - 64
  encodedKey : EncodedByteList (byteView s.mem) (s.regs.get .rdi) input
  encodedMessage : EncodedByteList (byteView s.mem) (s.regs.get .rsi) message
  capacityAt : s.mem.readSize .q (s.regs.get .rdx) = BitVec.ofNat 64 capacity
  capacityMin : 8 ≤ capacity
  capacitySize : capacity < 2 ^ 64
  pc : s.rip = routineAddress base entry
  live : s.ms = none
  direction : s.flags.df = false
  available : profileEntryFrameBytes fast ≤ (s.regs.get .rsp).toNat
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  keyAligned : (s.regs.get .rdi).toNat % 8 = 0
  messageAligned : (s.regs.get .rsi).toNat % 8 = 0
  scratchAligned : (s.regs.get .rdx).toNat % 8 = 0
  macAligned : (s.regs.get .rcx).toNat % 8 = 0
  shaAligned : (profileEntrySHA fast os base).toNat % 16 = 0
  keyValid : (entryInputKey s keyExtent).Valid
  messageValid : (entryMessage s messageExtent).Valid
  scratchValid : (entryScratch s capacity).Valid
  macValid : (entryMac s).Valid
  returnValid : (entryReturn s).Valid
  entryTextValid : (entryImage base).Valid
  keyTextValid : (profileEntryKeyText fast os base).Valid
  finishTextValid : (profileEntryFinishText fast os base).Valid
  shaTextValid : (profileEntrySHAText fast os base).Valid
  stackKey : (profileEntryWorkspace fast s).Disjoint (entryInputKey s keyExtent)
  stackMessage : (profileEntryWorkspace fast s).Disjoint (entryMessage s messageExtent)
  stackScratch : (profileEntryWorkspace fast s).Disjoint (entryScratch s capacity)
  stackMac : (profileEntryWorkspace fast s).Disjoint (entryMac s)
  returnMac : (entryReturn s).Disjoint (entryMac s)
  returnScratch : (entryReturn s).Disjoint (entryScratch s capacity)
  scratchKey : (entryScratch s capacity).Disjoint (entryInputKey s keyExtent)
  scratchMessage : (entryScratch s capacity).Disjoint (entryMessage s messageExtent)
  scratchMac : (entryScratch s capacity).Disjoint (entryMac s)
  macKey : (entryMac s).Disjoint (entryInputKey s keyExtent)
  macMessage : (entryMac s).Disjoint (entryMessage s messageExtent)
  stackText : ∀ p, (profileEntryWorkspace fast s).Contains p → ¬ ProfileEntryImages fast os base p
  scratchText : ∀ p, (entryScratch s capacity).Contains p → ¬ ProfileEntryImages fast os base p
  macText : ∀ p, (entryMac s).Contains p → ¬ ProfileEntryImages fast os base p
  keyCanonical : ∀ p, (entryInputKey s keyExtent).Contains p → canonical p = true
  messageCanonical : ∀ p, (entryMessage s messageExtent).Contains p → canonical p = true
  scratchCanonical : ∀ p, (entryScratch s capacity).Contains p → canonical p = true
  macCanonical : ∀ p, (entryMac s).Contains p → canonical p = true
  stackCanonical : ∀ p, (profileEntryWorkspace fast s).Contains p → canonical p = true
  codeCanonical : ∀ p, ProfileEntryImages fast os base p → canonical p = true
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  keyRead : ∀ p, (entryInputKey s keyExtent).Contains p → authority.readable p
  messageRead : ∀ p, (entryMessage s messageExtent).Contains p → authority.readable p
  scratchRead : ∀ p, (entryScratch s capacity).Contains p → authority.readable p
  scratchWrite : ∀ p, (entryScratch s capacity).Contains p → authority.writable p
  macWrite : ∀ p, (entryMac s).Contains p → authority.writable p
  stackRead : ∀ p, (profileEntryWorkspace fast s).Contains p → authority.readable p
  stackWrite : ∀ p, (profileEntryWorkspace fast s).Contains p → authority.writable p
  returnRead : ∀ p, (entryReturn s).Contains p → authority.readable p ∧ canonical p = true
  shaRead : ∀ p, (profileEntrySHAText fast os base).Contains p → authority.readable p
  execute : ∀ p, ProfileEntryImages fast os base p → authority.executable p
  entryLoaded : entry.Loaded (routineAddress base entry) s.mem.read
  keyLoaded : (KeyProfile.x86Key os fast).Loaded (routineAddress base key) s.mem.read
  finishLoaded : (FinishProfile.x86Finish os fast).Loaded (routineAddress base finish) s.mem.read
  shaLoaded : finishSHALoaded fast (profileEntrySHA fast os base) s

theorem profile_entry_key_sha (fast : Bool) (os : System) (base : Val) :
    relocatedKeyTarget os fast (routineAddress base key) = profileEntrySHA fast os base := by
  unfold relocatedKeyTarget profileEntrySHA FinishProfile.x86SHATarget routineAddress
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  rw [EntryProfile.x86_shared_sha os fast]

def profileEntryScope (fast : Bool) (os : System) (base : Val) (s : Cpu)
    (keyExtent messageExtent capacity : Nat) : BorrowScope where
  shared p := ProfileEntryImages fast os base p ∨ (entryInputKey s keyExtent).Contains p ∨
    (entryMessage s messageExtent).Contains p ∨ (entryReturn s).Contains p
  exclusive p := (profileEntryWorkspace fast s).Contains p ∨ (entryScratch s capacity).Contains p ∨ (entryMac s).Contains p

def profileEntryAuthority (fast : Bool) (os : System) (base : Val) (s : Cpu)
    (keyExtent messageExtent capacity : Nat) (authority : Authority) : Authority :=
  let scope := profileEntryScope fast os base s keyExtent messageExtent capacity
  ⟨fun p => authority.readable p ∧ scope.protected p, fun p => authority.writable p ∧ scope.exclusive p,
    fun p => authority.executable p ∧ scope.protected p⟩

theorem profile_entry_frame_min (fast : Bool) : 128 ≤ profileEntryFrameBytes fast := by
  cases fast <;> decide

theorem profile_entry_key_fits (fast : Bool) : profileKeyFrameBytes fast + 128 ≤ profileEntryFrameBytes fast := by
  cases fast <;> decide

theorem profile_entry_saved_slice (fast : Bool) (s : Cpu) :
    regionSlice (profileEntryWorkspace fast s) (profileEntryFrameBytes fast - 48) 48 = entrySaved s := by
  unfold profileEntryWorkspace
  rw [stackRegion_slice _ _ _ _ (Nat.sub_le _ _)]
  have room : 48 ≤ profileEntryFrameBytes fast := Nat.le_trans (by decide) (profile_entry_frame_min fast)
  rw [Nat.sub_sub_self room]
  rfl

theorem profile_entry_key_block_slice (fast : Bool) (s : Cpu) :
    regionSlice (profileEntryWorkspace fast s) (profileEntryFrameBytes fast - 120) 64 = entryKeyBlock s := by
  unfold profileEntryWorkspace
  rw [stackRegion_slice _ _ _ _ (Nat.sub_le _ _)]
  have room : 120 ≤ profileEntryFrameBytes fast := Nat.le_trans (by decide) (profile_entry_frame_min fast)
  rw [Nat.sub_sub_self room, entryKeyBlock, entry_slice s 704 64 (by decide)]

theorem profile_entry_helper_return_slice (fast : Bool) (s : Cpu) :
    regionSlice (profileEntryWorkspace fast s) (profileEntryFrameBytes fast - 128) 8 = entryHelperReturn s := by
  unfold profileEntryWorkspace
  rw [stackRegion_slice _ _ _ _ (Nat.sub_le _ _), Nat.sub_sub_self (profile_entry_frame_min fast),
    entryHelperReturn, entry_slice s 696 8 (by decide)]

theorem profile_entry_key_frame_slice (fast : Bool) (s called : Cpu)
    (stack : called.regs.get .rsp = s.regs.get .rsp - 128#64) :
    regionSlice (profileEntryWorkspace fast s) (profileEntryFrameBytes fast - (profileKeyFrameBytes fast + 128))
      (profileKeyFrameBytes fast) = profileKeyFrame fast called := by
  unfold profileEntryWorkspace profileKeyFrame
  rw [stackRegion_slice _ _ _ _ (Nat.sub_le _ _), Nat.sub_sub_self (profile_entry_key_fits fast), stack]
  congr 1
  rw [BitVec.sub_sub, BitVec.ofNat_add, BitVec.add_comm]

theorem profile_entry_finish_frame_slice (fast : Bool) (s called : Cpu)
    (stack : called.regs.get .rsp = s.regs.get .rsp - 128#64) :
    regionSlice (profileEntryWorkspace fast s) 0 (finishSHAFrameBytes fast + 192) =
      profileFinishWorkspace fast called := by
  unfold profileEntryWorkspace profileFinishWorkspace
  rw [stackRegion_slice _ _ _ _ (by omega), Nat.sub_zero, stack]
  congr 1
  rw [BitVec.sub_sub]
  change (s.regs.get .rsp - BitVec.ofNat 64 (finishSHAFrameBytes fast + 320)) =
    (s.regs.get .rsp - (128#64 + BitVec.ofNat 64 (finishSHAFrameBytes fast + 192)))
  congr 1
  rw [← BitVec.ofNat_add]
  simp only [Nat.add_comm 128, Nat.add_assoc]

end Crypto.HMACSHA256.X86_64
