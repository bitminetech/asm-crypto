import Proofs.KzgChallenge.X86AcceleratedHash
import Proofs.KzgChallenge.X86Fetched
import Proofs.KzgChallenge.X86Hash
import Proofs.KzgFrFromDigest.X86Call

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment ImageLoaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open EthLib.Cryptography.Kzg (Blob Bytes48)

def blobRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 131072⟩
def commitmentRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 48⟩
def resultRegion (s : Cpu) : Region := ⟨s.regs.get .rcx, 32⟩
def capacityRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, 8⟩
def scratchData (s : Cpu) := s.regs.get .rdx + 8#64
def workRegion (s : Cpu) : Region := workspace (scratchData s)
def linkage (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def domainRegion (base : Val) : Region := ⟨domainBase base, 16⟩
def ownedStack (s : Cpu) : Region := ⟨s.regs.get .rsp - 568#64, 568⟩
def codeRegion (image : Image) (base : Val) : Region := ⟨base, byteLength (chunks image)⟩
def Image.accelerated : Image → Bool
  | .linuxShaProbe | .linuxShaRunner | .windowsShaProbe | .windowsShaRunner | .macosShaProbe => true
  | _ => false

def hashBytes (image : Image) : Array UInt8 :=
  if image.accelerated then Crypto.X86_64.SHA.image else Crypto.X86_64.image

def HashLoaded (image : Image) (base : Val) (s : Cpu) : Prop :=
  ∀ i, i < (hashBytes image).size →
    s.mem.read (callTarget image base true + BitVec.ofNat 64 i) = (hashBytes image)[i]!.toBitVec

def hashRegion (image : Image) (base : Val) : Region :=
  ⟨callTarget image base true, (hashBytes image).size⟩

def sharedRegions (image : Image) (base : Val) (s : Cpu) : List Region :=
  let digest := callTarget image base false
  [blobRegion s, commitmentRegion s, capacityRegion s, linkage s, domainRegion base, codeRegion image base, hashRegion image base,
   Crypto.Kzg.FrFromDigest.X86_64.codeRegion digest, Crypto.Kzg.FrFromDigest.X86_64.multiplyCodeRegion digest,
   Crypto.Kzg.FrFromDigest.X86_64.radixRegion digest, Crypto.Kzg.FrFromDigest.X86_64.constantsRegion digest]

def exclusiveRegions (s : Cpu) : List Region := [resultRegion s, workRegion s, ownedStack s]

def scope (image : Image) (base : Val) (s : Cpu) : BorrowScope where
  shared p := ∃ r ∈ sharedRegions image base s, r.Contains p
  exclusive p := ∃ r ∈ exclusiveRegions s, r.Contains p

structure Invocation (image : Image) (base : Val) where
  cpu : Cpu
  blob : Blob
  commitment : Bytes48
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  direction : cpu.flags.df = false
  enough : 131240 ≤ (cpu.mem.readSize .q (cpu.regs.get .rdx)).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  availableStack : 568 ≤ (cpu.regs.get .rsp).toNat
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  aligned : ∀ r ∈ [blobRegion cpu, commitmentRegion cpu, resultRegion cpu, workRegion cpu], r.base.toNat % 8 = 0
  valid : ∀ r ∈ sharedRegions image base cpu ++ exclusiveRegions cpu, r.Valid
  borrow : ∀ w ∈ exclusiveRegions cpu, ∀ r ∈ sharedRegions image base cpu, w.Disjoint r
  resultWork : (resultRegion cpu).Disjoint (workRegion cpu)
  stackResult : (ownedStack cpu).Disjoint (resultRegion cpu)
  stackWork : (ownedStack cpu).Disjoint (workRegion cpu)
  canonicalData : ∀ p, (scope image base cpu).protected p → canonical p = true
  grants : ScopedAuthority (scope image base cpu) authority
  readable : ∀ p, (scope image base cpu).protected p → authority.readable p
  writable : ∀ p, (scope image base cpu).exclusive p → authority.writable p
  execute : ∀ r ∈ [codeRegion image base, hashRegion image base,
    Crypto.Kzg.FrFromDigest.X86_64.codeRegion (callTarget image base false),
    Crypto.Kzg.FrFromDigest.X86_64.multiplyCodeRegion (callTarget image base false)],
    ∀ p, r.Contains p → authority.executable p
  executableReadonly : ∀ p, authority.executable p → ¬authority.writable p
  loaded : loaded (chunks image) base cpu
  hashLoaded : HashLoaded image base cpu
  baseAligned : base.toNat % 16 = 0
  domainLow : cpu.mem.readSize .q (domainBase base) = domainLowWord
  domainHigh : cpu.mem.readSize .q (domainBase base + 8#64) = domainHighWord
  blobBytes : ∀ i : Fin 131072, cpu.mem.read ((blobRegion cpu).base + BitVec.ofNat 64 i.val) =
    (ByteArray.mk blob.toArray)[i.val]!.toBitVec
  commitmentBytes : ∀ i : Fin 48, cpu.mem.read ((commitmentRegion cpu).base + BitVec.ofNat 64 i.val) =
    (ByteArray.mk commitment.toArray)[i.val]!.toBitVec

-- The binder checks the wrapper base. Both positive and negative rel32
-- displacements preserve the SHA-NI constant table's alignment.
theorem Invocation.hashAlignment {image : Image} {base : Val} (c : Invocation image base)
    (fast : image.accelerated = true) : (callTarget image base true).toNat % 16 = 0 := by
  have delta : (BitVec.ofInt 64 image.linked.shaOffset).toNat % 16 = 0 := by
    cases image <;> first | contradiction | decide +kernel
  simp only [callTarget, if_true, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  rw [Nat.add_mod, c.baseAligned, delta]

abbrev Invocation.Environment {image : Image} {base : Val} (c : Invocation image base) :=
  Crypto.X86_64.Environment (scope image base c.cpu)

theorem Invocation.wrapper_authority {image : Image} {base : Val} (c : Invocation image base) :
    Crypto.X86_64.Linked.CodeAuthority (chunks image) base c.authority := by
  have shared : codeRegion image base ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have valid := c.valid (codeRegion image base) (List.mem_append_left _ shared)
  refine ⟨?_, c.executableReadonly⟩
  intro j within
  have mem := Crypto.ARM64.Imported.caller_region_contains_offset _ valid j within
  exact ⟨c.canonicalData _ (.inl ⟨_, shared, mem⟩), c.execute (codeRegion image base) (by simp) _ mem⟩

end Crypto.Kzg.Challenge.X86_64
