import Proofs.KzgBitReversal.X86Native
import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgBitReversal.X86InvocationTrace
import Proofs.KzgBitReversal.X86Platform

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event ReportedAccess platformState)

def codeRegion (base : Val) : Region := ⟨base, 144⟩
def scratchRegion (s : Cpu) : Region := ⟨(stackRegion s).base, 56⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def callScope (base : Val) (bits stride : Nat) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (linkRegion s).Contains p
  exclusive p := (arena (s.regs.get .rdi) bits stride).Contains p ∨ (scratchRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  bits : Nat
  stride : Nat
  bitsPositive : 0 < bits
  bitsFit : bits < 64
  strideFit : stride < 2 ^ 64
  multiple : stride % 16 = 0
  length : cpu.regs.get .rsi = BitVec.ofNat 64 (2 ^ bits)
  size : cpu.regs.get .rdx = BitVec.ofNat 64 stride
  arrayAligned : stride ≠ 0 → (cpu.regs.get .rdi).toNat % 8 = 0
  pc : cpu.rip = base
  live : cpu.ms = none
  loaded : loaded x86Instructions base cpu
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  codeExtent : (codeRegion base).Valid
  stackExtent : (stackRegion cpu).Valid
  arrayExtent : (arena (cpu.regs.get .rdi) bits stride).Valid
  arrayStack : (arena (cpu.regs.get .rdi) bits stride).Disjoint (stackRegion cpu)
  arrayCode : (arena (cpu.regs.get .rdi) bits stride).Disjoint (codeRegion base)
  stackCode : (stackRegion cpu).Disjoint (codeRegion base)
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  readStack : ∀ p, (stackRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  writeScratch : ∀ p, (scratchRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  arrayAccess : ∀ p, (arena (cpu.regs.get .rdi) bits stride).Contains p →
    canonical p = true ∧ authority.readable p ∧ authority.writable p
  permissions : ScopedAuthority (callScope base bits stride cpu) authority
  wx : ∀ p, authority.executable p → ¬authority.writable p

def Invocation.Environment {base : Val} (c : Invocation base) :=
  Crypto.X86_64.Environment (callScope base c.bits c.stride c.cpu)

theorem image_length : byteLength x86Instructions = 144 := by decide +kernel

private theorem Invocation.codeAt {base : Val} (c : Invocation base) (n : Nat) (inside : n < 144) :
    (codeRegion base).Contains (base + BitVec.ofNat 64 n) :=
  caller_region_contains_offset _ c.codeExtent _ inside

private theorem Invocation.legal {base : Val} (c : Invocation base) : CodeCanonical base :=
  fun n hi => (c.codeAccess _ (c.codeAt n hi)).1

private theorem Invocation.codeGrants {base : Val} (c : Invocation base) : CodeGrants base c.authority :=
  ⟨fun j inside => c.codeAccess _ (c.codeAt j (by simpa only [image_length] using inside)), c.wx⟩

private theorem Invocation.writeGrants {base : Val} (c : Invocation base) :
    ∀ j < 56, let p := (stackRegion c.cpu).base + BitVec.ofNat 64 j
      canonical p = true ∧ c.authority.writable p := by
  intro j inside
  have valid : (scratchRegion c.cpu).Valid := by
    have full := c.stackExtent
    change (stackRegion c.cpu).base.toNat + 64 ≤ 2 ^ 64 at full
    change (stackRegion c.cpu).base.toNat + 56 ≤ 2 ^ 64
    omega
  exact c.writeScratch _ (caller_region_contains_offset _ valid _ inside)

private theorem Invocation.arenaGrants {base : Val} (c : Invocation base) :
    ArenaGrants c.authority (c.cpu.regs.get .rdi) c.bits c.stride := by
  intro i j inside
  dsimp only
  have rights (k : Nat) (byte : k < 8) :=
    c.arrayAccess (address (c.cpu.regs.get .rdi) i (⟨8 * j + k, by omega⟩ : Fin c.stride))
      (address_in_arena c.arrayExtent i ⟨8 * j + k, by omega⟩)
  constructor <;> intro k byte
  all_goals rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  · exact ⟨(rights k byte).1, (rights k byte).2.1⟩
  · exact ⟨(rights k byte).1, (rights k byte).2.2⟩

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  values : entries (bits := c.bits) (stride := c.stride) (c.cpu.regs.get .rdi) out.mem.read =
    reference (entries (c.cpu.regs.get .rdi) c.cpu.mem.read)
  abi : Restored c.cpu out
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (callScope base c.bits c.stride c.cpu).protected p →
    ¬(callScope base c.bits c.stride c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

private theorem Replay.borrow_frame {bytes : List (Array UInt8)} {base : Val} {rights : Authority}
    {s t : Cpu} {code : List Instr} {events : List Event} (run : Replay bytes base rights s code events t)
    {borrow : BorrowScope} (allowed : ScopedAuthority borrow rights) (p : Val)
    (outside : ¬borrow.exclusive p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i code trace data live fetched form observed grants later ih =>
    obtain ⟨effect, touches, memory, _⟩ := local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
    have noStore : ¬effect.touches p := by
      intro hit
      obtain ⟨access, recorded, writes, atByte⟩ := touches _ hit
      have owns := authorized_event (event := (s.rip, i, data)) allowed
        (fun addr access => (grants.1 addr access).2)
        (fun a seen addr access => (grants.2 a seen addr access).2)
      exact outside (owns.2.1 p ⟨access, recorded, writes, atByte⟩)
    exact ih.trans (by rw [memory, effect.frame _ _ noStore])

set_option maxRecDepth 8192 in
theorem run_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ serial out events, Replay x86Instructions base c.authority c.cpu (invocationCode c.bits c.stride) events serial ∧
      ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧
      events.length ≤ (invocationCode c.bits c.stride).length ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.bits c.stride c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let serial := execute (invocationCode c.bits c.stride) c.cpu
  obtain ⟨events, replay⟩ := invocation_replay c.bits c.stride c.cpu c.pc c.live c.legal c.returnCanonical
    c.bitsFit c.strideFit c.multiple c.length c.size c.arrayExtent c.stackExtent c.arrayStack
    c.loaded c.codeGrants c.writeGrants c.readStack c.arenaGrants
  have effect := serial_call c.bits c.stride c.cpu c.pc c.live c.legal c.returnCanonical c.bitsFit c.strideFit
    c.multiple c.length c.size c.arrayExtent c.stackExtent c.arrayStack
  have protectedCode (j : Nat) (inside : j < byteLength x86Instructions) :
      (callScope base c.bits c.stride c.cpu).protected (base + BitVec.ofNat 64 j) :=
    Or.inl (Or.inl (c.codeAt j (by simpa only [image_length] using inside)))
  obtain ⟨mem, scheduled, kept⟩ := replay.scheduled env c.permissions protectedCode 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  refine ⟨serial, {serial with mem := mem}, events, replay, scheduled, ?_, ⟨?_, ?_, replay.keeps_platform, ?_⟩,
    replay.borrowed_accesses c.permissions⟩
  · rw [replay.event_count]
  · rw [← effect.values]
    funext i j
    exact kept _ (Or.inr (Or.inl (address_in_arena c.arrayExtent i j)))
  · exact ⟨effect.abi.link, effect.abi.stack, effect.abi.live, effect.abi.saved⟩
  · intro p held outside
    exact (kept p held).trans (replay.borrow_frame c.permissions p outside)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => callScope base c.bits c.stride c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound c := (invocationCode c.bits c.stride).length
  scheduled := fun {base} c env events out => ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := a.bits = b.bits ∧ a.stride = b.stride ∧ a.cpu.regs.get .rdi = b.cpu.regs.get .rdi ∧
    a.cpu.regs.get .rsp = b.cpu.regs.get .rsp ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

namespace kzg_bit_reversal

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨_, out, events, _, native, bound, result, access⟩ := run_call call env
    exact ⟨out, events, native, bound, result, fun e eligible a recorded =>
      (List.mem_singleton.mp recorded).symm ▸ access e eligible⟩
  · intro base a b envA envB same profile
    obtain ⟨_, outA, eventsA, runA, scheduledA, _, _, _⟩ := run_call a envA
    obtain ⟨_, outB, eventsB, runB, scheduledB, _, _, _⟩ := run_call b envB
    have trace : eventsA = eventsB := by
      rcases same with ⟨bits, stride, array, stack, _⟩
      rw [runA.observations_eq, runB.observations_eq, ← bits, ← stride]
      exact invocation_trace a.bits a.stride a.pc b.pc a.live b.live a.legal a.returnCanonical b.returnCanonical
        a.bitsFit a.strideFit a.multiple a.length (by rw [bits]; exact b.length) a.size (by rw [stride]; exact b.size)
        a.arrayExtent a.stackExtent a.arrayStack array stack
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, (eventsA.map profile).sum, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩

#print axioms equal
end kzg_bit_reversal
end Crypto.KzgBitReversal.X86_64
