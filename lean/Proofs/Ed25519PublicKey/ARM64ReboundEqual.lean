import Proofs.Ed25519PublicKey.ARM64ReboundComplete
import Proofs.Ed25519PublicKey.ARM64ReboundRootExpansion
import Proofs.Ed25519PublicKey.ARM64ReboundScope
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey (reference)
open Crypto.Reference.SHA512Block (Word)

structure Invocation (base : Word) where
  windows : Bool
  cpu : Arm64.State
  seed : Vector UInt8 32
  entry : RootArithmeticMemory windows base (publicKeyScope windows base cpu) cpu
  input : RootExpansionMemory windows base (publicKeyScope windows base cpu) cpu seed

structure Result {base : Word} (call : Invocation base) (out : Arm64.State) : Prop where
  value : fieldAt out (call.cpu.readReg64 .x1) = reference call.seed
  abi : PublicKeyABI call.cpu out
  shared : ∀ p, (publicKeyScope call.windows base call.cpu).shared p →
    out.mem.cells p = call.cpu.mem.cells p

def Invocation.env {base : Word} (call : Invocation base) :=
  BorrowEnvironment (publicKeyScope call.windows base call.cpu) (fun _ => True)

structure Invocation.PubliclyAgrees {base : Word} (a b : Invocation base) : Prop where
  profile : a.windows = b.windows
  stack : a.cpu.sp = b.cpu.sp
  seedAddress : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  outputAddress : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
  returnAddress : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := fun {base} call => publicKeyScope call.windows base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 70000000
  scheduled := fun call env events out => LinkedSchedule env 0 call.cpu events out
  costed := fun call env _ events out units => LinkedSchedule env 0 call.cpu events out ∧ units = events.length
  samePublic := Invocation.PubliclyAgrees

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  have physical := reboundRootExpansion call.input
  obtain ⟨events, serialOut, _, serial, _, abi, _, result, _, count⟩ :=
    reboundPublicKey_matched call.entry call.entry physical physical rfl rfl rfl rfl
  have permissions := call.entry.permissions
  obtain ⟨out, scheduled, cpu, cells, frame⟩ := serial.scheduledFrame permissions env
  exact ⟨out, events, scheduled, count,
    ⟨(output_agrees call.entry.geometry.outputValid cells).trans result, abi_agrees abi cpu,
      fun p held => frame p (.inl held) (call.entry.geometry.separates p held)⟩,
    fun e seen access picked => (List.mem_singleton.mp picked).symm ▸ serial.borrowed_accesses permissions e seen⟩

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨wa, s, seedS, entryS, inputS⟩ := a
  obtain ⟨wb, t, seedT, entryT, inputT⟩ := b
  have profile : wa = wb := same.profile
  subst wb
  have right := reboundRootExpansion inputT
  have stack := same.stack
  have physicalT := Eq.mpr
    (congrArg (fun p => PhysicalExpandCall wa (base + 832#64) p (rootExpandEntry t) seedT
      (expandAuthority t.sp (hashBase wa (base + 832#64)))) stack) right
  obtain ⟨events, _, _, pathS, pathT, _, _, _, _, _⟩ :=
    reboundPublicKey_matched entryS entryT (reboundRootExpansion inputS) physicalT
      stack same.seedAddress same.outputAddress same.returnAddress
  obtain ⟨outS, runS, _, _, _⟩ := pathS.scheduledFrame entryS.permissions envA
  obtain ⟨outT, runT, _, _, _⟩ := pathT.scheduledFrame entryT.permissions envB
  exact ⟨outS, outT, events, events.length, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩

namespace ed25519_public_key

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end ed25519_public_key

end Crypto.Ed25519.PublicKey.ARM64.Rebound
