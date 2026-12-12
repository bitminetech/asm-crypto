import Proofs.Ed25519Expand.X86HashEntryData
import Proofs.Ed25519Expand.X86WrapperTrace
import Proofs.SHA512Blocks.X86OrdinaryEntry

namespace Crypto.Ed25519.Expand.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset stackRegion
  stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Blocks.X86_64.Caller (LinkedImage AuthorityFlows Routine)
open Crypto.Keccak256 (byteLength)

def seedRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 64⟩
def frameRegion (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 1160
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def rootImage (windows : LinkProfile) (base : Val) : Region := ⟨base, byteLength (expandImage windows)⟩
def shaImage (windows : LinkProfile) (base : Val) : Region := ⟨base + hashOffset windows, 2624⟩

def rootScope (windows : LinkProfile) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (seedRegion s).Contains p ∨ (linkRegion s).Contains p ∨
    (rootImage windows base).Contains p ∨ (shaImage windows base).Contains p
  exclusive p := (outputRegion s).Contains p ∨ (frameRegion s).Contains p

structure Invocation (base : Val) (windows : LinkProfile) where
  cpu : Cpu
  seed : Vector UInt8 32
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  seedValid : (seedRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  outputAligned : (cpu.regs.get .rsi).toNat % 8 = 0
  stackSpace : 1160 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  linkValid : (linkRegion cpu).Valid
  rootValid : (rootImage windows base).Valid
  shaValid : (shaImage windows base).Valid
  outputSeed : (outputRegion cpu).Disjoint (seedRegion cpu)
  outputFrame : (outputRegion cpu).Disjoint (frameRegion cpu)
  outputLink : (outputRegion cpu).Disjoint (linkRegion cpu)
  outputRoot : (outputRegion cpu).Disjoint (rootImage windows base)
  outputSHA : (outputRegion cpu).Disjoint (shaImage windows base)
  frameSeed : (frameRegion cpu).Disjoint (seedRegion cpu)
  frameRoot : (frameRegion cpu).Disjoint (rootImage windows base)
  frameSHA : (frameRegion cpu).Disjoint (shaImage windows base)
  canon : ∀ p, (rootScope windows base cpu).protected p → canonical p = true
  readSeed : ∀ p, (seedRegion cpu).Contains p → authority.readable p
  readLink : ∀ p, (linkRegion cpu).Contains p → authority.readable p
  readFrame : ∀ p, (frameRegion cpu).Contains p → authority.readable p
  readSHA : ∀ p, (shaImage windows base).Contains p → authority.readable p
  readClamp : ∀ j, j = 0 ∨ j = 31 → authority.readable (cpu.regs.get .rsi + BitVec.ofNat 64 j)
  writeFrame : ∀ p, (frameRegion cpu).Contains p → authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → authority.writable p
  execRoot : ∀ p, (rootImage windows base).Contains p → authority.executable p
  execSHA : ∀ p, (shaImage windows base).Contains p → authority.executable p
  linkCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  rootCode : loaded (expandImage windows) base cpu
  shaCode : LinkedImage (base + hashOffset windows) cpu
  seedBytes : ∀ i : Fin 32, cpu.mem.read (cpu.regs.get .rdi + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec

def Invocation.windows {base : Val} {profile : LinkProfile} (_ : Invocation base profile) := profile

def Invocation.scope {base : Val} {windows : LinkProfile} (c : Invocation base windows) : BorrowScope := rootScope c.windows base c.cpu

def Invocation.granted {base : Val} {windows : LinkProfile} (c : Invocation base windows) : Authority where
  readable p := c.scope.protected p ∧ c.authority.readable p
  writable := c.scope.exclusive
  executable p := (rootImage c.windows base).Contains p ∨ (shaImage c.windows base).Contains p

theorem Invocation.flows {base : Val} {windows : LinkProfile} (c : Invocation base windows) : AuthorityFlows c.granted c.authority := by
  refine ⟨fun p h => h.2, ?_, ?_⟩
  · rintro p (out | stack)
    · exact c.writeOutput p out
    · exact c.writeFrame p stack
  · rintro p (root | sha)
    · exact c.execRoot p root
    · exact c.execSHA p sha

theorem Invocation.scoped {base : Val} {windows : LinkProfile} (c : Invocation base windows) : ScopedAuthority c.scope c.granted := by
  refine ⟨fun _ h => h.1, fun _ h => h, ?_⟩
  rintro p (root | sha)
  · exact .inl (.inr (.inr (.inl root)))
  · exact .inl (.inr (.inr (.inr sha)))

theorem Invocation.frameValid {base : Val} {windows : LinkProfile} (c : Invocation base windows) : (frameRegion c.cpu).Valid :=
  stackRegion_valid _ _ c.stackSpace

theorem Invocation.noWriteShared {base : Val} {windows : LinkProfile} (c : Invocation base windows) {p : Val}
    (shared : c.scope.shared p) : ¬ c.scope.exclusive p := by
  intro writing
  rcases shared with seed | link | root | sha <;> rcases writing with out | stack
  · exact c.outputSeed p ⟨out, seed⟩
  · exact c.frameSeed p ⟨stack, seed⟩
  · exact c.outputLink p ⟨out, link⟩
  · have endStack := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 1160 c.stackSpace
    change (c.cpu.regs.get .rsp).toNat ≤ p.toNat ∧ _ at link
    change _ ∧ p.toNat < ((c.cpu.regs.get .rsp - 1160#64).toNat + 1160) at stack
    change (c.cpu.regs.get .rsp - 1160#64).toNat + 1160 = _ at endStack
    omega
  · exact c.outputRoot p ⟨out, root⟩
  · exact c.frameRoot p ⟨stack, root⟩
  · exact c.outputSHA p ⟨out, sha⟩
  · exact c.frameSHA p ⟨stack, sha⟩

theorem Invocation.codeGrant {base : Val} {windows : LinkProfile} (c : Invocation base windows) :
    CodeAuthority (expandImage c.windows) base c.granted := by
  refine ⟨?_, ?_⟩
  · intro i inside
    have root := caller_region_contains_offset _ c.rootValid i inside
    exact ⟨c.canon _ (.inl (.inr (.inr (.inl root)))), .inl root⟩
  · intro p code
    exact c.noWriteShared (.inr (.inr code))

theorem Invocation.frameSlice {base : Val} {windows : LinkProfile} (c : Invocation base windows) (off len : Nat) (fits : off + len ≤ 1160)
    {p : Val} (at' : (regionSlice (frameRegion c.cpu) off len).Contains p) : (frameRegion c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.frameValid fits _ at'

theorem Invocation.prefix {base : Val} {windows : LinkProfile} (c : Invocation base windows) :
    ExpandPrefixPlacement c.windows base c.granted c.cpu := by
  apply expandPrefix_fromMemory
  refine ⟨c.pc, c.live, c.codeGrant, c.rootCode, ?_, ?_, ?_⟩
  · intro j hj
    have slice : regionSlice (frameRegion c.cpu) 1032 128 =
        ⟨c.cpu.regs.get .rsp - 128#64, 128⟩ := stackRegion_slice _ _ _ _ (by decide)
    have within : (regionSlice (frameRegion c.cpu) 1032 128).Contains
        (c.cpu.regs.get .rsp - 128#64 + BitVec.ofNat 64 j) := by
      rw [slice]
      exact caller_region_contains_offset _ (slice ▸ regionSlice_valid _ _ _ c.frameValid (by change 1032 + 128 ≤ 1160; decide)) j hj
    have stack := c.frameSlice 1032 128 (by decide) within
    exact ⟨c.canon _ (.inr (.inr stack)), .inr stack⟩
  · intro j hj
    have seed := caller_region_contains_offset _ c.seedValid j hj
    exact ⟨c.canon _ (.inl (.inl seed)), .inl (.inl seed), c.readSeed _ seed⟩
  · have atStart := caller_region_contains_offset _ c.shaValid 0 (by change 0 < 2624; decide)
    apply c.canon
    exact .inl (.inr (.inr (.inr (by simpa only [shaImage, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using atStart))))

theorem Invocation.snapshot {base : Val} {windows : LinkProfile} (c : Invocation base windows) : ExpandSeedSnapshot c.cpu := by
  have header : regionSlice (frameRegion c.cpu) 1040 56 =
      ⟨c.cpu.regs.get .rsp - 120#64, 56⟩ := stackRegion_slice _ _ _ _ (by decide)
  have saved : regionSlice (frameRegion c.cpu) 1112 48 = ⟨savedBase c.cpu, 48⟩ := stackRegion_slice _ _ _ _ (by decide)
  have gap (offset len : Nat) {r : Region} (bounds : offset + len ≤ 1160)
      (slice : regionSlice (frameRegion c.cpu) offset len = r) (i : Fin 32) :
      r.bytes ≤ (c.cpu.regs.get .rdi + BitVec.ofNat 64 i.val - r.base).toNat := by
    apply caller_outside_delta _ (slice ▸ regionSlice_valid _ _ _ c.frameValid bounds)
    intro overlaps
    have seed := caller_region_contains_offset _ c.seedValid i.val i.isLt
    exact c.frameSeed _ ⟨c.frameSlice _ _ bounds (slice.symm ▸ overlaps), seed⟩
  exact ⟨⟨c.live, gap 1040 56 (by decide) header⟩, gap 1112 48 (by decide) saved⟩

theorem Replay.keepsShared {base : Val} {windows : LinkProfile} (c : Invocation base windows) {s out events}
    (r : Replay c.windows base c.granted s events out) (p : Val) (shared : c.scope.shared p) :
    out.mem.read p = s.mem.read p :=
  r.frame p (fun e seen writes => c.noWriteShared shared ((r.borrowed c.scoped e seen).2.1 p writes))

end Crypto.Ed25519.Expand.X86_64
