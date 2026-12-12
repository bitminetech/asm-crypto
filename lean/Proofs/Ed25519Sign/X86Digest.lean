import Proofs.Ed25519Sign.X86HashAdmission

namespace Crypto.Ed25519.Sign.X86_64.Digest

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (EncodedByteList regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView Event savedReg ObservedByte)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.Hash.X86_64 (NativeCall SamePublic HashResult localGrants hashScope ownedCode hashCode
  openingFrame prefixRegion countRegion callerLink wrapperRegion shaRegion outputRegion hash_native_matched)
open Crypto.SHA512Blocks.X86_64.Caller (Routine)
open Multiply (slice_members)
open private based adr mov lea_based lea_relative mov_effect from Proofs.Ed25519Sign.X86Stages

set_option maxRecDepth 12000

theorem Text.transfer {profile base scope phys s t} {events} (text : Text profile base scope phys s)
    (run : Replay scope s events t) (stable : ∀ p, scope.shared p → ¬scope.exclusive p) :
    Text profile base scope phys t := by
  have shaFixed : ∀ p, (shaText profile base).Contains p → t.mem.read p = s.mem.read p :=
    fun p h => run.frame p (stable p (text.shaOwned p h))
  refine { text with
    wrapper := text.wrapper.transfer run stable
    sha := shaImage_transfer text.sha text.shaValid shaFixed
    iv := ?_
    countWords := ?_ }
  · intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have atByte := caller_region_contains_offset (shaText profile base) text.shaValid (2560 + i.val : Nat) (by
      have := i.isLt
      change 2560 + i.val < 2624
      omega)
    rw [show shaBase profile base = (shaText profile base).base from rfl, shaFixed _ atByte,
      BitVec.ofNat_add, ← BitVec.add_assoc]
    exact text.iv i
  · intro slot
    have hold : ∀ p, (lengthRegion slot base).Contains p → t.mem.read p = s.mem.read p :=
      fun p h => run.frame p (stable p (text.countOwned slot p h))
    have word := readWord_slice (before := s) (after := t) (text.countValid slot) 0
      (by change 8 ≤ 8; decide) hold
    have held : t.mem.readSize .q (countAddress slot base) = s.mem.readSize .q (countAddress slot base) := by
      simpa only [BitVec.add_zero, lengthRegion] using word
    exact held.trans (text.countWords slot)

theorem Message.transfer {scope phys s t addr message extent} {events}
    (msg : Message scope phys s addr message extent) (run : Replay scope s events t)
    (stable : ∀ p, scope.shared p → ¬scope.exclusive p) : Message scope phys t addr message extent := by
  refine { msg with encoded := msg.encoded.preserved msg.layout msg.fits msg.valid ?_ }
  intro p h
  exact congrArg (fun b => some (none, b)) (run.frame p (stable p (msg.owned p h)))

structure Ready {profile base scope initial} (root : EntryInput profile base scope initial)
    (slot : Slot) (s : Cpu) where
  parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64
  pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)
  live : s.ms = none
  target : canonical (address base) = true
  returnWord : (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
    base + BitVec.ofNat 64 (stageSite slot.stage + 5)
  text : Text profile base scope root.physical (childEntry slot.stage s)
  message : ByteList
  extent : Nat
  msg : Message scope root.physical (childEntry slot.stage s) (s.regs.get .rbx) message extent
  prefixBytes : ByteArray
  prefixSize : prefixBytes.size = 8 * slot.words
  prefixData : ∀ i : Fin prefixBytes.size, (childEntry slot.stage s).mem.read
    (s.regs.get .rsp + BitVec.ofNat 64 slot.prefix + BitVec.ofNat 64 i.val) = prefixBytes[i.val]!.toBitVec
  total : prefixBytes.size + message.bytes.size < 2^64

def Ready.call {profile base scope initial root slot s} (c : @Ready profile base scope initial root slot s) :
    NativeCall profile (address base) :=
  childCall root slot s c.parentStack c.pc c.live c.target c.returnWord c.text c.message c.extent
    c.msg c.prefixBytes c.prefixSize c.prefixData c.total

theorem Ready.contains {profile base scope initial root slot s} (c : @Ready profile base scope initial root slot s) :
    (∀ p, c.call.scope.protected p → scope.protected p) ∧
      (∀ p, c.call.scope.exclusive p → scope.exclusive p) := by
  have g := regions slot base initial s c.parentStack c.pc c.live c.target
  have shape := dispatch_shape slot base s c.pc c.live c.target
  have prefFits : 1176 + slot.prefix + slot.prefix ≤ 1712 := by cases slot <;> decide
  have outFits : 1176 + slot.dest + 64 ≤ 1712 := by cases slot <;> decide
  have write (p : Val) (h : c.call.scope.exclusive p) : scope.exclusive p := by
    change (openingFrame (childEntry slot.stage s)).Contains p ∨
      (outputRegion (childEntry slot.stage s)).Contains p at h
    rcases h with h | h
    · exact slice_members root 64 1104 (by decide) p (g.1 ▸ h)
    · exact slice_members root _ 64 outFits p (g.2.2.2.2 ▸ h)
  refine ⟨?_, write⟩
  intro p h
  rcases h with (h | h | h | h | h | h) | h
  · exact .inr (slice_members root _ _ prefFits p (g.2.2.1 ▸ h))
  · exact .inl (c.text.countOwned slot p (g.2.2.2.1 ▸ h))
  · exact .inl (c.msg.owned p (shape.2.2.2.2.2.1 ▸ h))
  · exact .inr (slice_members root 1168 8 (by decide) p (g.2.1 ▸ h))
  · exact .inl (c.text.wrapper.owned p h)
  · exact .inl (c.text.shaOwned p h)
  · exact .inr (write p h)

theorem Ready.scoped {profile base scope initial root slot s} (c : @Ready profile base scope initial root slot s) :
    ScopedAuthority scope (localGrants profile (address base) c.call.cpu c.call.words c.call.extent c.call.physical) := by
  have inner := Crypto.Ed25519.Hash.X86_64.localGrants.scoped profile (address base)
    c.call.cpu c.call.words c.call.extent c.call.physical
  exact ⟨fun p h => c.contains.1 p (inner.read p h), fun p h => c.contains.2 p (inner.write p h),
    fun p h => c.contains.1 p (inner.exec p h)⟩

private theorem setup_saved (slot : Slot) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) (i : Fin 6) :
    (childEntry slot.stage s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  rw [child_dispatch_model slot.stage base s pc live (loc.symm ▸ target)]
  cases slot <;> fin_cases i <;>
    simp (config := {decide := true}) [Slot.stage, stageSetup, Crypto.ChaCha20.X86_64.execute,
      lea_based, lea_relative, mov_effect, live, savedReg, Regs.get_set_ne]

structure Completed {profile base scope initial} {root : EntryInput profile base scope initial}
    {slot : Slot} {s : Cpu} (c : Ready root slot s) (out : Cpu) : Prop where
  result : HashResult c.call.cpu out c.prefixBytes c.message.bytes
  pc : out.rip = base + BitVec.ofNat 64 (stageSite slot.stage + 5)
  stack : out.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  frame : ∀ p, ¬c.call.scope.exclusive p → out.mem.read p = c.call.cpu.mem.read p

theorem pairedChild {profile base scope initial other}
    {a : EntryInput profile base scope initial} {b : EntryInput profile base scope other}
    {slot s t} (c : Ready a slot s) (d : Ready b slot t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (descriptor : s.regs.get .rbx = t.regs.get .rbx)
    (offset : c.message.offset = d.message.offset) (count : c.message.bytes.size = d.message.bytes.size) :
    ∃ u v events, Replay scope c.call.cpu events u ∧ Replay scope d.call.cpu events v ∧
      events.length ≤ 13000 * c.message.bytes.size + 930000 ∧ Completed c u ∧ Completed d v := by
  have l := dispatch_shape slot base s c.pc c.live c.target
  have r := dispatch_shape slot base t d.pc d.live d.target
  have same : SamePublic c.call d.call :=
    ⟨rfl, l.2.1.trans (stack ▸ r.2.1.symm), c.returnWord.trans d.returnWord.symm,
      l.2.2.2.1.trans (stack ▸ r.2.2.2.1.symm), l.2.2.2.2.1.trans r.2.2.2.2.1.symm,
      l.2.2.2.2.2.1.trans (descriptor.trans r.2.2.2.2.2.1.symm),
      l.2.2.2.2.2.2.trans (stack ▸ r.2.2.2.2.2.2.symm), offset, count⟩
  obtain ⟨events, u, v, runC, runD, resultC, resultD, work⟩ := hash_native_matched c.call d.call same
  have codeC (r) : ownedCode profile (address base) scope r := by
    have code : ownedCode profile (address base) c.call.scope r :=
      hashCode c.call.stream.wrapperValid c.call.stream.initLink.imageValid r
    cases r <;> exact fun j fit => c.contains.1 _ (code j fit)
  have codeD (r) : ownedCode profile (address base) scope r := by
    have code : ownedCode profile (address base) d.call.scope r :=
      hashCode d.call.stream.wrapperValid d.call.stream.initLink.imageValid r
    cases r <;> exact fun j fit => d.contains.1 _ (code j fit)
  refine ⟨u, v, events, Replay.ofHash runC c.scoped codeC, Replay.ofHash runD d.scoped codeD, work,
    ⟨resultC, resultC.returnPC.trans c.returnWord, ?_,
      fun i => (resultC.saved i).trans (setup_saved slot base s c.pc c.live c.target i), ?_⟩,
    ⟨resultD, resultD.returnPC.trans d.returnWord, ?_,
      fun i => (resultD.saved i).trans (setup_saved slot base t d.pc d.live d.target i), ?_⟩⟩
  · rw [resultC.stack, show c.call.cpu.regs.get .rsp = _ from l.2.1, BitVec.sub_add_cancel]
  · intro p h
    exact runC.frame p (fun e seen write =>
      h ((runC.borrowed (Crypto.Ed25519.Hash.X86_64.localGrants.scoped ..) e seen).2.1 p write))
  · rw [resultD.stack, show d.call.cpu.regs.get .rsp = _ from r.2.1, BitVec.sub_add_cancel]
  · intro p h
    exact runD.frame p (fun e seen write =>
      h ((runD.borrowed (Crypto.Ed25519.Hash.X86_64.localGrants.scoped ..) e seen).2.1 p write))

#print axioms pairedChild

end Crypto.Ed25519.Sign.X86_64.Digest
