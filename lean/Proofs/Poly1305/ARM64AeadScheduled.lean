import Proofs.Poly1305.ARM64AeadSerial
import Proofs.ARM64.ImportedScheduledGuarantees

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Reference (ByteList)

structure AeadResult {base mode} (call : AeadInvocation base mode) (out : Arm64.State) : Prop where
  running : out.status = .Running
  returns : out.pc = call.cpu.readReg64 .lr
  abi : ModeledCPUABI call.cpu out
  status : (aeadReference call).status = some (out.readReg64 .x0).toNat
  output : ∀ value, (aeadReference call).output = some value →
    value.WellFormed ∧ EncodedByteList out.mem (call.cpu.readReg64 .x4) value
  unchanged : ∀ p, (aeadScope base mode call.cpu call.text call.aad call.capacity).protected p →
    ¬(aeadStack call.cpu).Contains p →
    aeadResultExtent (aeadReference call) ≤ (p - call.cpu.readReg64 .x4).toNat →
    out.mem.cells p = call.cpu.mem.cells p

theorem aead_scheduled {base mode} (call : AeadInvocation base mode) (env : call.Environment) :
    ∃ out events, AeadSchedule base env 0 call.cpu events out ∧ events.length ≤ aeadStepBound call ∧
      AeadResult call out ∧ AeadTrace call events ∧
      ∀ e ∈ events, CallAccess (aeadScope base mode call.cpu call.text call.aad call.capacity) (observedAccessEvent e) := by
  obtain ⟨serial, events, run, bound, result, trace⟩ := aead_serial call
  obtain ⟨out, execution, hardware, frame⟩ := run.scheduled env call.permissions 0 call.cpu rfl (fun _ _ => rfl)
  have abi := modeled_abi_from_saved run.abi_fields result.stack result.saved
  have status := congrArg (fun s : Arm64.State => s.readReg64 .x0) hardware
  simp only [projection_read64] at status
  refine ⟨out, events, execution, bound, ⟨(congrArg Arm64.State.status hardware).symm.trans result.running,
    (congrArg Arm64.State.pc hardware).symm.trans result.returns,
    modeled_abi_of_projection _ _ _ _ rfl hardware abi, result.status.trans (congrArg (some ∘ BitVec.toNat) status), ?_, ?_⟩,
    trace, run.borrowed_accesses call.permissions⟩
  · intro value h
    obtain ⟨layout, encoded⟩ := result.output value h
    refine ⟨layout, encoded.preserved layout (mode.reference_capacity call.key call.nonce call.text call.aad call.capacity h).le call.outputExtent ?_⟩
    intro p owned
    exact (frame p (.inr (.inr owned))).symm
  · intro p owned exterior untouched
    exact (frame p owned).symm.trans (result.frame p (caller_outside_delta _ call.stackExtent p exterior) untouched)

end Crypto.Poly1305.ARM64
