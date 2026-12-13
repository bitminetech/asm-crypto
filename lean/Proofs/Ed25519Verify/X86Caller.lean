import Proofs.Ed25519Verify.X86NegateStage
import Proofs.Ed25519Verify.X86EncodeStage
import Proofs.Ed25519Verify.X86VectorBlocks
import Proofs.Ed25519Verify.X86DecodeStage
import Proofs.Ed25519Verify.X86KeyGateReplay
import Proofs.Ed25519Verify.X86Return
import Proofs.Ed25519Verify.X86Compare

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid stackRegion_slice stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64 (LinkProfile)
open Crypto.Ed25519.Sign.X86_64.Digest (Message)
open Crypto.Ed25519.PointEncode (Encoding)
open Native (Replay)

def rootRegion (base : Val) : Region := ⟨base, byteLength image⟩
def signatureRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, 64⟩
def flagRegion (s : Cpu) : Region := ⟨s.regs.get .rcx, 8⟩
def returnRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def orderRegion (base : Val) : Region := ⟨base + 0x1a60#64, 32⟩
def basePointRegion (base : Val) : Region := ⟨base + 0x1ae8#64, 128⟩

structure EntryInput (profile : LinkProfile) (base : Val) (scope : BorrowScope) (s : Cpu) where
  physical : Authority
  pc : s.rip = base
  live : s.ms = none
  frameInput : FrameInput scope s physical
  root : Crypto.Ed25519.Sign.X86_64.Encode.CodeResources scope physical s base image
  key : KeyInput scope s physical
  signatureValid : (signatureRegion s).Valid
  signatureOwned : ∀ p, (signatureRegion s).Contains p → scope.shared p
  signatureRead : ∀ p, (signatureRegion s).Contains p → physical.readable p
  returnValid : (returnRegion s).Valid
  returnOwned : ∀ p, (returnRegion s).Contains p → scope.shared p
  returnRead : ∀ p, (returnRegion s).Contains p → physical.readable p
  returnCanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  flagValid : (flagRegion s).Valid
  flagOwned : ∀ p, (flagRegion s).Contains p → scope.exclusive p
  flagWrite : ∀ p, (flagRegion s).Contains p → physical.writable p
  flagApart : (flagRegion s).Disjoint (frame s)
  writes : ∀ p, scope.exclusive p → (frame s).Contains p ∨ (flagRegion s).Contains p
  message : ByteList
  extent : Nat
  msg : Message scope physical s (s.regs.get .rsi) message extent
  decoder : DecoderText scope base s physical
  decoderLiteral : ∀ off, (Crypto.Ed25519.PointDecode.X86_64.Slot.literal off).Valid →
    Crypto.Ed25519.FePow.X86_64.fieldAt s (decoderBase base + BitVec.ofNat 64 off) =
      Crypto.Ed25519.PointDecode.X86_64.literalValue off
  hash : HashText profile base scope physical s
  reduce : Resources base scope physical s
  multiply : Crypto.Ed25519.Sign.X86_64.Multiply.Text (multiplySignBase base) scope s physical
  encode : EncodeText base scope physical s
  basePointValid : (basePointRegion base).Valid
  basePointOwned : ∀ p, (basePointRegion base).Contains p → scope.shared p
  basePointRead : ∀ p, (basePointRegion base).Contains p → physical.readable p
  basePointBytes : Crypto.Ed25519.PointAdd.X86_64.pointAt s (basePointRegion base).base =
    Crypto.Ed25519.PublicKey.basePointBytes

namespace EntryInput

theorem total {profile base scope s} (c : EntryInput profile base scope s) :
    64 + c.message.bytes.size < 2^64 := by
  by_contra! tooLarge
  have layout := c.msg.layout.2.2.2
  have bound := c.msg.fits
  have valid := c.msg.valid
  change (s.regs.get .rsi).toNat + c.extent ≤ 2^64 at valid
  have address : (⟨s.regs.get .rsi, c.extent⟩ : Region).Contains (0x800000000000#64) := by
    change (s.regs.get .rsi).toNat ≤ 140737488355328 ∧
      140737488355328 < (s.regs.get .rsi).toNat + c.extent
    omega
  have mapped := c.frameInput.canonical _ (.inl (c.msg.owned _ address))
  have gap : canonical (0x800000000000#64) = false := by decide +kernel
  rw [gap] at mapped
  contradiction

theorem frameValid {profile base scope s} (c : EntryInput profile base scope s) : (frame s).Valid :=
  stackRegion_valid _ _ c.frameInput.space

theorem frameOffset {profile base scope s} (c : EntryInput profile base scope s)
    (off bytes j : Nat) (fits : off + bytes ≤ 1840) (within : j < bytes) :
    (frame s).Contains ((s.regs.get .rsp - BitVec.ofNat 64 (1840 - off)) + BitVec.ofNat 64 j) := by
  have slice := stackRegion_slice (s.regs.get .rsp) 1840 off bytes (by omega)
  apply regionSlice_inside _ _ _ c.frameValid fits
  change (regionSlice (Crypto.HMACSHA256.stackRegion _ _) off bytes).Contains _
  rw [slice]
  exact caller_region_contains_offset _ (slice ▸ regionSlice_valid _ _ _ c.frameValid fits) j within

def localAuthority {profile base scope s} (c : EntryInput profile base scope s) : Authority where
  readable p := scope.protected p ∧ c.physical.readable p
  writable p := scope.exclusive p ∧ c.physical.writable p
  executable p := (rootRegion base).Contains p ∧ c.physical.executable p

theorem localScoped {profile base scope s} (c : EntryInput profile base scope s) :
    ScopedAuthority scope c.localAuthority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun p h => .inl (c.root.owned p h.1)⟩

theorem ownsText {profile base scope s} (c : EntryInput profile base scope s) :
    ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j) :=
  fun j inside => .inl (c.root.owned _ (caller_region_contains_offset _ c.root.valid j inside))

theorem keepsText {profile base scope s} (c : EntryInput profile base scope s) :
    ∀ j < byteLength image, ¬scope.exclusive (base + BitVec.ofNat 64 j) :=
  fun j inside => c.frameInput.separate _ (c.root.owned _ (caller_region_contains_offset _ c.root.valid j inside))

theorem textAuthority {profile base scope s} (c : EntryInput profile base scope s) :
    CodeAuthority image base c.localAuthority := by
  refine ⟨?_, fun p h wrote => c.frameInput.separate p (c.root.owned p h.1) wrote.1⟩
  intro j inside
  have there := caller_region_contains_offset _ c.root.valid j inside
  exact ⟨c.frameInput.canonical _ (.inl (c.root.owned _ there)), there, c.root.exec _ there⟩

theorem rootBytes {profile base scope s t events} (c : EntryInput profile base scope s)
    (past : Replay scope s events t) : loaded image base t :=
  fun j fit => (congrArg UInt8.ofBitVec (past.frame _ (c.keepsText j fit))).trans (c.root.bytes j fit)

theorem localEntry {profile base scope s} (c : EntryInput profile base scope s) :
    ∃ events, Replay scope s events (entered s) ∧ events.length = 7 ∧
      events = Crypto.SHA512Block.X86_64.blockObservation save s := by
  obtain ⟨events, run, cost, trace⟩ :=
    entry_replay c.pc c.live c.root.bytes c.textAuthority c.localScoped c.ownsText (by
      intro j fits
      have inside := c.frameOffset 1792 48 j (by decide) fits
      exact ⟨c.frameInput.canonical _ (.inr (c.frameInput.own _ inside)),
        c.frameInput.own _ inside, c.frameInput.write _ inside⟩)
  exact ⟨events, Replay.ofSign run, cost, trace⟩

theorem dispatch {profile base scope s t past} (c : EntryInput profile base scope s)
    (stage : Stage) (prior : Replay scope s past t)
    (sp : t.regs.get .rsp = s.regs.get .rsp - 664#64)
    (pc : t.rip = base + BitVec.ofNat 64 stage.start)
    (live : t.ms = none) (target : canonical (stage.address base) = true) :
    Replay scope t (stage.trace base (t.regs.get .rsp)) (stage.entry t) ∧
      EnteredStage stage base t (stage.entry t) := by
  refine ⟨Replay.ofSign (stage.dispatch pc live (c.rootBytes prior) c.textAuthority c.localScoped c.ownsText ?_ target),
    stage.entered base t pc live target⟩
  intro j fit
  rw [sp, BitVec.sub_sub]
  exact c.frameInput.own _ (c.frameOffset 1168 8 j (by decide) fit)

theorem vectors {profile base scope s t} (c : EntryInput profile base scope s)
    (sp : t.regs.get .rsp = s.regs.get .rsp - 664#64)
    (pk : t.regs.get .rbx = s.regs.get .rdi) (sig : t.regs.get .r12 = s.regs.get .rdx) :
    VectorInputs scope t := by
  refine ⟨?_, ?_, ?_⟩
  · intro j fit
    rw [sig]
    exact .inl (c.signatureOwned _ (caller_region_contains_offset _ c.signatureValid _ (by change j < 64; omega)))
  · intro j fit
    rw [pk]
    exact .inl (c.key.hold _ (caller_region_contains_offset _ c.key.valid _ fit))
  · intro j fit
    rw [sp]
    exact c.frameInput.own _ (c.frameOffset 1176 616 j (by decide) fit)

end EntryInput

end Crypto.Ed25519.Verify.X86_64
