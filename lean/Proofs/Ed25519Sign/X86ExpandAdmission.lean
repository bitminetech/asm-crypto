import Proofs.Ed25519Sign.X86Memory
import Proofs.Ed25519Expand.X86Equal

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint
  stackRegion_slice stackRegion_valid frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Blocks.X86_64.Caller (LinkedImage)
open Crypto.Ed25519.Expand.X86_64 (expandImage hashOffset)

set_option maxRecDepth 12000

def expandText (profile : LinkProfile) (base : Val) : Region :=
  ⟨childBase base .expand, byteLength (expandImage (expandProfile profile))⟩

def shaText (profile : LinkProfile) (base : Val) : Region := ⟨shaBase profile base, 2624⟩

structure EntryInput (profile : LinkProfile) (base : Val) (scope : BorrowScope) (s : Cpu) where
  seed : Vector UInt8 32
  physical : Authority
  pc : s.rip = base
  live : s.ms = none
  stackSpace : 1712 ≤ (s.regs.get .rsp).toNat
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  rootValid : (rootText base).Valid
  seedValid : (seedRegion s).Valid
  expandValid : (expandText profile base).Valid
  shaValid : (shaText profile base).Valid
  rootImage : loaded image base s
  expandImageAt : loaded (expandImage (expandProfile profile)) (childBase base .expand) s
  shaImageAt : LinkedImage (shaBase profile base) s
  seedBytes : ∀ i : Fin 32, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) =
    seed[i.val].toBitVec
  canonical : ∀ p, scope.protected p → X86.canonical p = true
  rootOwned : ∀ p, (rootText base).Contains p → scope.shared p
  seedOwned : ∀ p, (seedRegion s).Contains p → scope.shared p
  expandOwned : ∀ p, (expandText profile base).Contains p → scope.shared p
  shaOwned : ∀ p, (shaText profile base).Contains p → scope.shared p
  frameOwned : ∀ p, (frame s).Contains p → scope.exclusive p
  writesInFrame : ∀ p, scope.exclusive p → (frame s).Contains p ∨ (signatureRegion s).Contains p
  sharedStable : ∀ p, scope.shared p → ¬scope.exclusive p
  readSeed : ∀ p, (seedRegion s).Contains p → physical.readable p
  readFrame : ∀ p, (frame s).Contains p → physical.readable p
  writeFrame : ∀ p, (frame s).Contains p → physical.writable p
  readSHA : ∀ p, (shaText profile base).Contains p → physical.readable p
  execRoot : ∀ p, (rootText base).Contains p → physical.executable p
  execExpand : ∀ p, (expandText profile base).Contains p → physical.executable p
  execSHA : ∀ p, (shaText profile base).Contains p → physical.executable p

namespace EntryInput

theorem frameValid {profile base scope s} (c : EntryInput profile base scope s) : (frame s).Valid :=
  stackRegion_valid _ _ c.stackSpace

theorem framePart {profile base scope s} (c : EntryInput profile base scope s)
    (off bytes : Nat) (fits : off + bytes ≤ 1712) :
    ∀ p, (regionSlice (frame s) off bytes).Contains p → (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frameValid fits

theorem frameOffset {profile base scope s} (c : EntryInput profile base scope s)
    (off bytes j : Nat) (fits : off + bytes ≤ 1712) (inside : j < bytes) :
    (frame s).Contains ((s.regs.get .rsp - BitVec.ofNat 64 (1712 - off)) + BitVec.ofNat 64 j) := by
  have slice := stackRegion_slice (s.regs.get .rsp) 1712 off bytes (by omega)
  apply c.framePart off bytes fits
  change (regionSlice (Crypto.HMACSHA256.stackRegion _ _) off bytes).Contains _
  rw [slice]
  exact caller_region_contains_offset _ (slice ▸ regionSlice_valid _ _ _ c.frameValid fits) j inside

def localAuthority {profile base scope s} (c : EntryInput profile base scope s) : Authority where
  readable p := scope.protected p ∧ c.physical.readable p
  writable p := scope.exclusive p ∧ c.physical.writable p
  executable p := (rootText base).Contains p ∧ c.physical.executable p

theorem localScoped {profile base scope s} (c : EntryInput profile base scope s) :
    ScopedAuthority scope c.localAuthority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun p h => .inl (c.rootOwned p h.1)⟩

theorem ownsText {profile base scope s} (c : EntryInput profile base scope s) :
    ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j) := by
  intro j inside
  exact .inl (c.rootOwned _ (caller_region_contains_offset _ c.rootValid j inside))

theorem textAuthority {profile base scope s} (c : EntryInput profile base scope s) :
    CodeAuthority image base c.localAuthority := by
  refine ⟨?_, fun p h wrote => c.sharedStable p (c.rootOwned p h.1) wrote.1⟩
  intro j inside
  have there := caller_region_contains_offset _ c.rootValid j inside
  exact ⟨c.canonical _ (.inl (c.rootOwned _ there)), there, c.execRoot _ there⟩

theorem localEntry {profile base scope s} (c : EntryInput profile base scope s) :
    ∃ events, Replay scope s events (entered s) ∧ events.length = 7 ∧
      events = Crypto.SHA512Block.X86_64.blockObservation save s := by
  apply entry_replay c.pc c.live c.rootImage c.textAuthority c.localScoped c.ownsText
  intro j fits
  have inside := c.frameOffset 1664 48 j (by decide) fits
  exact ⟨c.canonical _ (.inr (c.frameOwned _ inside)), c.frameOwned _ inside, c.writeFrame _ inside⟩

theorem runDispatch {profile base scope initial s} (c : EntryInput profile base scope initial)
    (stage : Stage) {events} (front : Replay scope initial events s)
    (stack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart stage)) (live : s.ms = none)
    (target : X86.canonical (childBase base stage) = true) :
    Replay scope s (dispatchTrace stage base (s.regs.get .rsp)) (childEntry stage s) ∧
      (childEntry stage s).mem.readSize .q ((childEntry stage s).regs.get .rsp) =
        base + BitVec.ofNat 64 (stageSite stage + 5) := by
  have root : loaded image base s := by
    intro j fits
    have there := caller_region_contains_offset _ c.rootValid j fits
    exact (congrArg UInt8.ofBitVec (front.frame _ (c.sharedStable _ (c.rootOwned _ there)))).trans (c.rootImage j fits)
  have d := dispatch_replay stage pc live root c.ownsText (fun j fits => by
    rw [stack, BitVec.sub_sub]
    exact c.frameOwned _ (c.frameOffset 1168 8 j (by decide) fits)) target
  exact ⟨d.1, d.2.2.2.1⟩

theorem dispatchKeeps {profile base scope initial s} (c : EntryInput profile base scope initial)
    (stage : Stage) (stack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart stage)) (live : s.ms = none)
    (target : X86.canonical (childBase base stage) = true) (p : Val)
    (outside : ¬(regionSlice (frame initial) 1168 8).Contains p) :
    (childEntry stage s).mem.read p = s.mem.read p := by
  apply child_dispatch_frame stage base s pc live target
  rw [stack, BitVec.sub_sub]
  have valid := regionSlice_valid (frame initial) 1168 8 c.frameValid (by change 1176 ≤ 1712; decide)
  have pos : regionSlice (frame initial) 1168 8 =
      ⟨initial.regs.get .rsp - (536#64 + 8#64), 8⟩ :=
    stackRegion_slice _ 1712 1168 8 (by decide)
  have gap := Crypto.ARM64.Imported.caller_outside_delta _ valid p outside
  rw [pos] at gap
  exact gap

theorem localDispatch {profile base scope s} (c : EntryInput profile base scope s) {events}
    (p : Replay scope s events (entered s)) :
    Replay scope (entered s) (dispatchTrace .expand base ((entered s).regs.get .rsp))
      (childEntry .expand (entered s)) ∧
      (childEntry .expand (entered s)).rip = childBase base .expand ∧
      (childEntry .expand (entered s)).regs.get .rsp = s.regs.get .rsp - 544#64 ∧
      (childEntry .expand (entered s)).mem.readSize .q ((childEntry .expand (entered s)).regs.get .rsp) =
        base + 38#64 ∧ (childEntry .expand (entered s)).ms = none := by
  obtain ⟨running, pc, regs, _⟩ := entered_shape s
  have readText : loaded image base (entered s) := by
    intro j inText
    change UInt8.ofBitVec ((entered s).mem.read (base + BitVec.ofNat 64 j)) = _
    exact (congrArg UInt8.ofBitVec (p.frame _ (c.sharedStable _ (c.rootOwned _
      (caller_region_contains_offset _ c.rootValid j inText))))).trans (c.rootImage j inText)
  have stack : (entered s).regs.get .rsp = s.regs.get .rsp - 536#64 := by
    rw [regs, Regs.get_set_same]
  have childCanon : X86.canonical (childBase base .expand) = true := by
    apply c.canonical
    apply Or.inl
    apply c.expandOwned
    simpa only [BitVec.add_zero] using caller_region_contains_offset (expandText profile base)
      c.expandValid 0 (by cases profile <;> change 0 < byteLength (expandImage _) <;> decide +kernel)
  have dispatched := dispatch_replay (base := base) (s := entered s) .expand
    (by rw [pc, c.pc]; rfl) (running.trans c.live) readText c.ownsText
    (fun j fits => by
      rw [stack, BitVec.sub_sub]
      exact c.frameOwned _ (c.frameOffset 1168 8 j (by decide) fits)) childCanon
  rw [stack, BitVec.sub_sub] at dispatched
  rw [stack]
  exact dispatched

end EntryInput

end Crypto.Ed25519.Sign.X86_64
