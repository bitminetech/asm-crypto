import Proofs.Ed25519PublicKey.X86CallerEqual
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

/-- Inputs and static resources for the exact core ABI and linked image. -/
structure Invocation (base : Val) where
  windows : Bool
  cpu : Cpu
  authority : Authority
  seed : Vector UInt8 32
  resources : RootPublicKeyResources windows base authority cpu
  link : RootReturnResources authority cpu
  geometry : CallerGeometry (x86Profile windows) base (cpu.regs.get .rsp) (cpu.regs.get .rdi) (cpu.regs.get .rsi)
  permissions : ScopedAuthority (publicKeyScope windows base cpu) authority
  bytes : ∀ j : Fin 32, cpu.mem.read (cpu.regs.get .rdi + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  value : fieldAt out (call.cpu.regs.get .rsi) = reference call.seed
  abi : PublicKeyABI call.cpu out
  platform : platformState out = platformState call.cpu
  shared : ∀ p, (publicKeyScope call.windows base call.cpu).shared p → out.mem.read p = call.cpu.mem.read p

def Invocation.env {base : Val} (call : Invocation base) :=
  Environment (publicKeyScope call.windows base call.cpu)

structure Invocation.PubliclyAgrees {base : Val} (a b : Invocation base) : Prop where
  profile : a.windows = b.windows
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  seedAddress : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  outputAddress : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  returnAddress : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := fun {base} call => publicKeyScope call.windows base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} call env events out => LinkedSchedule call.windows base call.authority env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule call.windows base call.authority env 0 call.cpu events out ∧ cost = events.length
  samePublic := Invocation.PubliclyAgrees

private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨events, out, _, law, _, count⟩ := publicKey_equalFromLinkedCaller_count call.resources call.resources
    call.link call.link call.geometry call.geometry call.permissions call.permissions call.bytes call.bytes
    env env rfl rfl rfl
  have r := law.execution
  exact ⟨out, events, r.schedule, count, ⟨r.reference, r.abi, r.platform, r.shared⟩,
    fun event seen acc selected => (List.mem_singleton.mp selected).symm ▸ law.accesses event seen⟩

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨wa, s, authS, seedS, rs, linkS, gs, scopeS, bytesS⟩ := a
  obtain ⟨wb, t, authT, seedT, rt, linkT, gt, scopeT, bytesT⟩ := b
  have profile : wa = wb := same.profile
  subst wb
  obtain ⟨events, outA, outB, lawA, lawB, _⟩ := publicKey_equalFromLinkedCaller_count rs rt
    linkS linkT gs gt scopeS scopeT bytesS bytesT envA envB same.stack same.seedAddress same.outputAddress
  exact ⟨outA, outB, events, events.length, ⟨lawA.execution.schedule, rfl⟩, ⟨lawB.execution.schedule, rfl⟩⟩

namespace ed25519_public_key

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun proof => proof.1)

end ed25519_public_key

end Crypto.Ed25519.PublicKey.X86_64
