import Proofs.KzgCellChallenge.X86AcceleratedHash
import Proofs.KzgCellChallenge.X86Fetched
import Proofs.KzgCellChallenge.Request
import Proofs.KzgFrFromDigest.X86Call
import Proofs.HMACSHA256.X86ShaEntry

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment ImageLoaded byteView)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

def shaBase (image : Image) (base : Val) : Val := base + BitVec.ofInt 64 image.linked.shaOffset
def digestBase (image : Image) (base : Val) : Val := base + BitVec.ofInt 64 image.linked.digestOffset
def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def frame (s : Cpu) : Region := ⟨s.regs.get .rsp - 568#64, 568⟩
def domainRegion (base : Val) : Region := ⟨base + 8536#64, 16⟩
def codeRegion (image : Image) (base : Val) : Region := ⟨base, byteLength (chunks image)⟩
def Image.accelerated : Image → Bool
  | .linuxShaProbe | .linuxShaRunner | .windowsShaProbe | .windowsShaRunner | .macosShaProbe => true
  | _ => false

def hashBytes (image : Image) : Array UInt8 :=
  if image.accelerated then Crypto.X86_64.SHA.image else Crypto.X86_64.image

def HashLoaded (image : Image) (base : Val) (s : Cpu) : Prop :=
  ∀ i, i < (hashBytes image).size →
    s.mem.read (shaBase image base + BitVec.ofNat 64 i) = (hashBytes image)[i]!.toBitVec

def hashRegion (image : Image) (base : Val) : Region := ⟨shaBase image base, (hashBytes image).size⟩

def executableRegions (image : Image) (base : Val) : List Region :=
  let digest := digestBase image base
  [codeRegion image base, hashRegion image base, Crypto.Kzg.FrFromDigest.X86_64.codeRegion digest,
    Crypto.Kzg.FrFromDigest.X86_64.multiplyCodeRegion digest]

def codeRegions (image : Image) (base : Val) (s : Cpu) : List Region :=
  let digest := digestBase image base
  [⟨base - 64#64, 64⟩, ⟨s.regs.get .rdx - 8#64, 8⟩, returnSlot s, domainRegion base, Crypto.Kzg.FrFromDigest.X86_64.radixRegion digest,
    Crypto.Kzg.FrFromDigest.X86_64.constantsRegion digest] ++ executableRegions image base

structure Invocation (image : Image) (base : Val) where
  cpu : Cpu
  args : Inputs
  request : args.Layout
  authority : Authority
  requestAddress : cpu.regs.get .rsi = request.base
  encoded : EncodedRequest (byteView cpu.mem) args request
  pc : cpu.rip = base
  baseAligned : base.toNat % 16 = 0
  live : cpu.ms = none
  direction : cpu.flags.df = false
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  availableStack : 568 ≤ (cpu.regs.get .rsp).toNat
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  geometry : Geometry args request (codeRegions image base cpu) (cpu.regs.get .rdi) (cpu.regs.get .rdx) (frame cpu)
  linkageSeparate : (returnSlot cpu).Disjoint (frame cpu)
  canonicalData : ∀ p, (scope request (codeRegions image base cpu) (cpu.regs.get .rdi) (cpu.regs.get .rdx)
    (frame cpu)).protected p → canonical p = true
  grants : ScopedAuthority (scope request (codeRegions image base cpu) (cpu.regs.get .rdi) (cpu.regs.get .rdx)
    (frame cpu)) authority
  readable : ∀ p, (scope request (codeRegions image base cpu) (cpu.regs.get .rdi) (cpu.regs.get .rdx)
    (frame cpu)).protected p → authority.readable p
  writable : ∀ p, (scope request (codeRegions image base cpu) (cpu.regs.get .rdi) (cpu.regs.get .rdx)
    (frame cpu)).exclusive p → authority.writable p
  executable : ∀ r ∈ executableRegions image base, ∀ p, r.Contains p → authority.executable p
  executableReadonly : ∀ p, authority.executable p → ¬authority.writable p
  loaded : loaded (chunks image) base cpu
  loadedRoutine : (routine image).Loaded base cpu.mem.read
  hashLoaded : HashLoaded image base cpu
  domainLow : cpu.mem.readSize .q (domainRegion base).base = 0x414243475a4b4352#64
  domainHigh : cpu.mem.readSize .q ((domainRegion base).base + 8#64) = 0x5f31565f5f484354#64

def Invocation.scope {image : Image} {base : Val} (c : Invocation image base) : BorrowScope :=
  Crypto.Kzg.CellChallenge.scope c.request (codeRegions image base c.cpu) (c.cpu.regs.get .rdi)
    (c.cpu.regs.get .rdx) (frame c.cpu)

theorem Invocation.hashAlignment {image : Image} {base : Val} (c : Invocation image base)
    (fast : image.accelerated = true) : (shaBase image base).toNat % 16 = 0 := by
  have delta : (BitVec.ofInt 64 image.linked.shaOffset).toNat % 16 = 0 := by
    cases image <;> first | contradiction | decide +kernel
  simp only [shaBase, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  rw [Nat.add_mod, c.baseAligned, delta]

abbrev Invocation.Environment {image : Image} {base : Val} (c : Invocation image base) := Crypto.X86_64.Environment c.scope

theorem Invocation.wrapper_authority {image : Image} {base : Val} (c : Invocation image base) :
    Crypto.X86_64.Linked.CodeAuthority (chunks image) base c.authority := by
  have member : codeRegion image base ∈ shared c.request (codeRegions image base c.cpu) := by
    simp [shared, codeRegions, executableRegions]
  have valid := c.geometry.valid _ (List.mem_append_left _ member)
  refine ⟨?_, c.executableReadonly⟩
  intro j within
  have mem := Crypto.ARM64.Imported.caller_region_contains_offset _ valid j within
  exact ⟨c.canonicalData _ (.inl ⟨_, member, mem⟩),
    c.executable (codeRegion image base) (by simp [executableRegions]) _ mem⟩

end Crypto.Kzg.CellChallenge.X86_64
