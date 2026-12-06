import Proofs.Ed25519PublicKey.ARM64CallerWhole
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (Word)

structure Invocation (base : Word) where
  windows : Bool
  cpu : Arm64.State
  seed : Vector UInt8 32
  images : PublicKeyLinkedCaller windows base cpu
  input : PublicKeyStaticInputs windows base cpu seed
  permissions : ScopedPermissions (publicKeyScope windows base cpu) cpu.mem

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
  stepBound := fun _ => instructionBound
  scheduled := fun call env events out => LinkedSchedule env 0 call.cpu events out
  costed := fun call env _ events out units => LinkedSchedule env 0 call.cpu events out ∧ units = events.length
  samePublic := Invocation.PubliclyAgrees

private theorem Invocation.traceInputs {base : Word} (call : Invocation base) :
    PublicKeyReferencePlacement call.windows base call.cpu call.seed ∧ PublicKeyTraceInvocation call.windows base call.cpu :=
  publicKey_bindTraceFromCaller (publicKey_placementFromCaller call.images call.input call.permissions)
    call.input.seedBytes call.input.initialHash call.input.readSeed call.input.readBase call.input.basePoint
    call.input.coefficient call.input.geometry call.input.aligned call.input.readStack call.input.stableStack
    call.input.writeStack call.permissions

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨data, placed⟩ := call.traceInputs
  obtain ⟨_, result, abi⟩ := publicKey_localResult placed.native data
  obtain ⟨events, serial, _, count⟩ := publicKey_linkedTracePublic_count placed placed rfl rfl rfl rfl
  obtain ⟨out, scheduled, cpu, cells, frame⟩ := serial.scheduledFrame call.permissions env
  exact ⟨out, events, scheduled, count,
    ⟨(output_agrees call.input.geometry.outputValid cells).trans result, abi_agrees abi cpu,
      fun p held => frame p (.inl held) (call.input.geometry.separates p held)⟩,
    fun e seen access picked => (List.mem_singleton.mp picked).symm ▸ serial.borrowed_accesses call.permissions e seen⟩

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨wa, s, seedS, imageS, inputS, rightsS⟩ := a
  obtain ⟨wb, t, seedT, imageT, inputT, rightsT⟩ := b
  have profile : wa = wb := same.profile
  subst wb
  let left : Invocation base := ⟨wa, s, seedS, imageS, inputS, rightsS⟩
  let right : Invocation base := ⟨wa, t, seedT, imageT, inputT, rightsT⟩
  obtain ⟨events, pathS, pathT, _⟩ := publicKey_linkedTracePublic_count left.traceInputs.2 right.traceInputs.2
    same.stack same.seedAddress same.outputAddress same.returnAddress
  obtain ⟨outS, runS, _, _, _⟩ := pathS.scheduledFrame rightsS envA
  obtain ⟨outT, runT, _, _, _⟩ := pathT.scheduledFrame rightsT envB
  exact ⟨outS, outT, events, events.length, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩

namespace ed25519_public_key

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end ed25519_public_key

end Crypto.Ed25519.PublicKey.ARM64
