import Proofs.Poly1305.ARM64MacFinish
import Proofs.Poly1305.ARM64LinkedABI
import Proofs.HMACSHA256.BorrowedNative
import Proofs.ARM64.ImportedScheduledGuarantees

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (poly1305)

def macStepBound {base : Word} (call : MacInvocation base) : Nat :=
  1625 + 90 * macFullLength call.message.bytes.size

structure MacResult {base : Word} (call : MacInvocation base) (out : Arm64.State) : Prop where
  returns : out.pc = call.cpu.readReg64 .lr
  running : out.status = .Running
  status : out.readReg64 .x0 = 0#64
  abi : ModeledCPUABI call.cpu out
  tag : readBytes out.mem (macTagRegion call.cpu).base 16 = poly1305 call.key call.message.bytes
  unchanged : ∀ p, (macScope base call.cpu call.message).protected p →
    ¬(macStackRegion call.cpu).Contains p → ¬(macTagRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6600000 in
private theorem scheduled_mac {base : Word} (call : MacInvocation base) (env : call.Environment) :
    ∃ out trace, LinkedSchedule base env 0 call.cpu trace out ∧ trace.length ≤ macStepBound call ∧
      MacResult call out ∧ MacTrace base call.traceInput trace ∧
      ∀ e ∈ trace, CallAccess (macScope base call.cpu call.message) (observedAccessEvent e) := by
  obtain ⟨finished, trace, run, bound, result, model⟩ := run_mac call
  obtain ⟨out, actual, cpu, cells⟩ := run.scheduled env call.permissionScope 0 call.cpu rfl (fun _ _ => rfl)
  have preserved := modeled_abi_from_saved run.abi_fields result.stack result.restored
  have tagMemory : readBytes out.mem (macTagRegion call.cpu).base 16 =
      readBytes finished.mem (macTagRegion call.cpu).base 16 := by
    apply Vector.ext
    intro i inside
    simp only [readBytes, Vector.getElem_ofFn]
    change UInt8.ofBitVec (out.mem.read8 ((macTagRegion call.cpu).base + BitVec.ofNat 64 i)) =
      UInt8.ofBitVec (finished.mem.read8 ((macTagRegion call.cpu).base + BitVec.ofNat 64 i))
    have owned := caller_region_contains_offset _ call.tagExtent i inside
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (cells _ (.inr (.inr owned))).symm)
  have status : finished.readReg64 .x0 = out.readReg64 .x0 := by
    simpa only [projection_read64] using congrArg (fun s : Arm64.State => s.readReg64 .x0) cpu
  refine ⟨out, trace, actual, bound, ⟨(congrArg Arm64.State.pc cpu).symm.trans result.returns,
    (congrArg Arm64.State.status cpu).symm.trans result.running, ?_,
    modeled_abi_of_projection _ _ _ _ rfl cpu preserved, tagMemory.trans result.tag, ?_⟩,
    model, run.borrowed_accesses call.permissionScope⟩
  · exact status.symm.trans result.status
  · intro p owned stack tag
    exact (cells p owned).symm.trans (result.frame p
      (caller_outside_delta _ call.tagExtent p tag) (caller_outside_delta _ call.stackExtent p stack))

def macSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := MacInvocation
  Environment := MacInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => macScope base call.cpu call.message
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := MacResult
  stepBound := macStepBound
  scheduled := fun {base} call env trace out => LinkedSchedule base env 0 call.cpu trace out
  costed := fun {base} call env _ trace out cost => LinkedSchedule base env 0 call.cpu trace out ∧ cost = trace.length
  samePublic a b := a.traceInput = b.traceInput

namespace poly1305_mac

def requirements : Stateless.Requirements := macSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine macSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, trace, native, bound, result, _, allowed⟩ := scheduled_mac call env
    exact ⟨out, trace, native, bound, result, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base left right envLeft envRight same _
    obtain ⟨a, trA, execA, _, _, modelA, _⟩ := scheduled_mac left envLeft
    obtain ⟨b, trB, execB, _, _, modelB, _⟩ := scheduled_mac right envRight
    have publicArgs : left.traceInput = right.traceInput := same
    rw [← publicArgs] at modelB
    rw [← modelA.determined modelB] at execB
    exact ⟨a, b, trA, trA.length, ⟨execA, rfl⟩, ⟨execB, rfl⟩⟩
  · intro base call env _ trace out cost native
    exact native.1

end poly1305_mac
end Crypto.Poly1305.ARM64
