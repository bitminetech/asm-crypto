import Proofs.ChaCha20.X86BlockTrace
import Proofs.ChaCha20.X86BlockScheduling
import Proofs.ChaCha20.X86BlockABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.X86_64 (Environment Event ReportedAccess byteView byteView_read)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

def blockKeyRegion (s : Cpu) : Region := ⟨keyAddress s, 32⟩
def blockNonceRegion (s : Cpu) : Region := ⟨nonceAddress s, 12⟩
def blockOutputRegion (s : Cpu) : Region := ⟨outputAddress s, 64⟩
def blockLinkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def blockImageRegion (base : Val) : Region := ⟨base, blockSize⟩
def blockLiteralRegion (base : Val) : Region := ⟨base + 0x480#64, 16⟩

def blockScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (blockKeyRegion s).Contains p ∨ (blockNonceRegion s).Contains p ∨
    (blockLinkRegion s).Contains p ∨ (blockImageRegion base).Contains p ∨ (blockLiteralRegion base).Contains p
  exclusive p := (blockOutputRegion s).Contains p

structure BlockInvocation (base : Val) where
  cpu : Cpu
  pc : cpu.rip = base
  code : loaded base cpu
  constants : cpu.readMem128 (base + 0x480#64) = constantVector
  live : cpu.stopped = false
  link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  keyAligned : (keyAddress cpu).toNat % 8 = 0
  nonceAligned : (nonceAddress cpu).toNat % 8 = 0
  outputAligned : (outputAddress cpu).toNat % 8 = 0
  keyExtent : (blockKeyRegion cpu).Valid
  nonceExtent : (blockNonceRegion cpu).Valid
  returnExtent : (blockLinkRegion cpu).Valid
  outputExtent : (blockOutputRegion cpu).Valid
  imageExtent : (blockImageRegion base).Valid
  literalExtent : (blockLiteralRegion base).Valid
  apartKey : (blockOutputRegion cpu).Disjoint (blockKeyRegion cpu)
  apartNonce : (blockOutputRegion cpu).Disjoint (blockNonceRegion cpu)
  apartLink : (blockOutputRegion cpu).Disjoint (blockLinkRegion cpu)
  apartImage : (blockOutputRegion cpu).Disjoint (blockImageRegion base)
  apartLiterals : (blockOutputRegion cpu).Disjoint (blockLiteralRegion base)
  authority : Authority
  grants : BlockAuthority base cpu authority
  scopeRights : ScopedAuthority (blockScope base cpu) authority
  executeImage : ∀ p, authority.executable p → (blockImageRegion base).Contains p

def BlockInvocation.Environment {base : Val} (c : BlockInvocation base) :=
  Crypto.X86_64.Environment (blockScope base c.cpu)

private theorem BlockInvocation.entry {base : Val} (c : BlockInvocation base) : BlockEntry c.cpu := by
  refine ⟨c.live, ?_, ?_, c.link, ?_⟩
  · rw [c.pc]
    exact c.constants
  · rw [c.pc]
    exact (c.grants.code 53 (by decide)).1
  · intro i hi
    apply caller_outside_delta _ c.outputExtent
    intro overlap
    exact c.apartLink _ ⟨overlap, caller_region_contains_offset _ c.returnExtent i hi⟩

private theorem BlockInvocation.exclusive {base : Val} (c : BlockInvocation base) :
    ∀ p, c.authority.executable p → ¬c.authority.writable p := by
  intro p fetch store
  exact c.apartImage p ⟨c.scopeRights.write p store, c.executeImage p fetch⟩

structure NativeBlockResult {base : Val} (c : BlockInvocation base) (out : Cpu) : Prop where
  output : readBytes (byteView out.mem) (outputAddress c.cpu) 64 =
    Crypto.Reference.chacha20Block (readBytes (byteView c.cpu.mem) (keyAddress c.cpu) 32)
      (UInt32.ofBitVec (blockCounter c.cpu)) (readBytes (byteView c.cpu.mem) (nonceAddress c.cpu) 12)
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.stopped = false
  regs : ∀ r, r ≠ .rax → r ≠ .rsp → out.regs.get r = c.cpu.regs.get r
  platform : blockPlatform out = blockPlatform c.cpu
  vectors : ∀ r, savedVector r = true → out.getXmm r = c.cpu.getXmm r
  outside : ∀ p, (blockScope base c.cpu).protected p → ¬(blockOutputRegion c.cpu).Contains p →
    out.mem.read p = c.cpu.mem.read p

attribute [local irreducible] runBlock blockPath

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem scheduled_block {base : Val} (c : BlockInvocation base) (env : c.Environment) :
    ∃ out events, BlockReplay base c.authority c.cpu blockPath events (runBlock c.cpu) ∧
      ScheduledBlockExecution base c.authority env 0 c.cpu events out ∧ events.length ≤ blockPath.length ∧
      NativeBlockResult c out ∧ ∀ e ∈ events, CallAccess (blockScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, replay⟩ := block_replay c.pc c.entry c.code c.authority c.grants c.exclusive
  have reference := block_serial c.cpu c.entry
  generalize eq : runBlock c.cpu = serial at replay reference ⊢
  have image (i : Nat) (inside : i < blockSize) : (blockScope base c.cpu).protected (atByte base i) :=
    .inl (.inr (.inr (.inr (.inl (caller_region_contains_offset _ c.imageExtent i inside)))))
  have live : serial.ms = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp reference.live)
  obtain ⟨m, scheduled, same⟩ := replay.schedule env c.scopeRights image 0 c.cpu.mem (KeepsBorrowed.refl (blockScope base c.cpu) c.cpu.mem.read) live
  obtain ⟨platform, vectors⟩ := replay.context
  refine ⟨_, events, replay, scheduled, replay.event_count.le,
    ⟨?_, reference.returns, reference.stack, reference.live, reference.registers, platform, vectors, ?_⟩,
    replay.borrowed_accesses c.scopeRights⟩
  · rw [← reference.reference]
    apply Vector.ext
    intro i hi
    have inside := caller_region_contains_offset _ c.outputExtent i hi
    have read : m.read (outputAddress c.cpu + BitVec.ofNat 64 i) =
        serial.mem.read (outputAddress c.cpu + BitVec.ofNat 64 i) := same _ (.inr inside)
    simp only [readBytes, Vector.getElem_ofFn, byteView_read, read]
  · intro a held outside
    have untouched := read8_of_cell a (reference.exterior a (caller_outside_delta _ c.outputExtent a outside))
    simp only [byteView_read] at untouched
    exact (same a held).trans untouched

def blockSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := BlockInvocation
  Environment := BlockInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => blockScope base c.cpu
  accesses := fun e => [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := NativeBlockResult
  stepBound := fun _ => blockPath.length
  scheduled := fun {base} c env events out => ScheduledBlockExecution base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledBlockExecution base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b :=
    SameBlockAddresses a.cpu b.cpu ∧
      a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

namespace chacha20_block

def requirements : Stateless.Requirements := blockSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine blockSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled_block c env
    exact ⟨out, events, native, bound, result, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, obsA, replayA, runA, _, _, _⟩ := scheduled_block a envA
    obtain ⟨outB, obsB, replayB, runB, _, _, _⟩ := scheduled_block b envB
    have eq := replayA.observed.symm.trans ((block_public_trace same.1 a.entry b.entry a.pc).trans replayB.observed)
    rw [← eq] at runB
    exact ⟨outA, outB, obsA, obsA.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost exec
    exact exec.1

end chacha20_block
end Crypto.ChaCha20.X86_64
