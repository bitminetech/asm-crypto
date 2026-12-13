import Proofs.Poly1305.ARM64AeadSerial
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.Poly1305.ARM64AeadTrace
import Proofs.Poly1305.BlocksPermissionView

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.ChaCha20 (readBytes)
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

private def AeadInvocation.scope {base mode} (c : AeadInvocation base mode) :=
  aeadScope base mode c.cpu c.text c.aad c.capacity

private noncomputable def AeadInvocation.view {base mode} (c : AeadInvocation base mode) : Arm64.State :=
  {c.cpu with mem := blocksPermissionView c.scope c.cpu.mem}

private theorem view_encoded {scope : BorrowScope} {mem : Arm64.Memory} {p text}
    (h : EncodedByteList mem p text) : EncodedByteList (blocksPermissionView scope mem) p text :=
  ⟨by simpa using h.size, by simpa using h.offset, by simpa using h.count, fun i => by simpa using h.bytes i⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem AeadInvocation.view_code {base mode} (c : AeadInvocation base mode) (r : LinkedRoutine)
    (member : r ∈ aeadRoutines mode) : (r.program base).CodeLoaded c.view.mem := by
  have image := c.code r member
  unfold Arm64.Program.CodeLoaded at image ⊢
  obtain ⟨aligned, valid, bytes⟩ := image
  refine ⟨aligned, valid, fun i hi => ?_⟩
  obtain ⟨value, rx, lazy⟩ := bytes i hi
  have len : (r.program base).code.length = (aeadCodeRegion base r).bytes := by
    have foldSize (items : List (Array UInt8)) (start : Array UInt8) :
        (items.foldl (· ++ ·) start).size = items.foldl (fun n bytes => n + bytes.size) start.size := by
      induction items generalizing start with
      | nil => rfl
      | cons first rest next => simp only [List.foldl_cons, next, Array.size_append]
    have foldSum (items : List (Array UInt8)) (start : Nat) :
        items.foldl (fun n bytes => n + bytes.size) start = start + (items.map Array.size).sum := by
      induction items generalizing start with
      | nil => simp
      | cons first rest next => simp only [List.foldl_cons, next, List.map_cons, List.sum_cons, Nat.add_assoc]
    simp [LinkedRoutine.program, routineImage, Crypto.HMACSHA256.ARM64.programAt, aeadCodeRegion,
      Crypto.Keccak256.byteLength, foldSize, foldSum]
  have owned : c.scope.protected _ := .inl (.inr ⟨r, member,
    caller_region_contains_offset _ (c.codeExtent r member) i (len ▸ hi)⟩)
  have grant := blocksView_permission owned rx
  exact ⟨(blocksView_read8 _ _ _).trans value, grant.1, grant.2.trans lazy⟩

private noncomputable def AeadInvocation.proofView {base mode} (c : AeadInvocation base mode) :
    AeadInvocation base mode where
  cpu := c.view
  code := c.view_code
  textEncoding := view_encoded c.textEncoding
  aadEncoding := view_encoded c.aadEncoding
  keyEncoding := by simpa [AeadInvocation.view, readBytes] using c.keyEncoding
  nonceEncoding := by simpa [AeadInvocation.view, readBytes] using c.nonceEncoding
  capacityEncoding := by simpa [AeadInvocation.view] using c.capacityEncoding
  inputRead r h p hp := blocksView_read _ _ _ (.inl (.inl ⟨r, h, hp⟩)) (c.inputRead r h p hp)
  capacityRead p hp := blocksView_read _ _ _ (.inr (.inr
    ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (Nat.add_le_add_left c.capacityHeader _)⟩)) (c.capacityRead p hp)
  outputWrite p hp := blocksView_write _ _ _ (.inr hp) (c.outputWrite p hp)
  ciphertextRead mode enough i hi := by
    have owned : (aeadOutputRegion c.cpu c.capacity).Contains
        (c.cpu.readReg64 .x4 + 24#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.outputExtent (24 + i) (by change 24 + i < c.capacity; omega)
    exact blocksView_read _ _ _ (.inr (.inr owned)) (c.ciphertextRead mode enough i hi)
  stackRead p hp := blocksView_read _ _ _ (.inr (.inl hp)) (c.stackRead p hp)
  stackWrite p hp := blocksView_write _ _ _ (.inl hp) (c.stackWrite p hp)
  __ := c

private theorem AeadInvocation.view_public {base mode} (c : AeadInvocation base mode) :
    SameAeadPublic c c.proofView := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => ?_⟩
  rfl

theorem aead_scheduled {base mode} (call : AeadInvocation base mode) (env : call.Environment) :
    ∃ out events, AeadSchedule base env 0 call.cpu events out ∧ events.length ≤ aeadStepBound call ∧
      AeadResult call out ∧ AeadTrace call events ∧
      ∀ e ∈ events, CallAccess (aeadScope base mode call.cpu call.text call.aad call.capacity) (observedAccessEvent e) := by
  obtain ⟨serial, events, run, bound, result, trace⟩ := aead_serial call
  obtain ⟨viewOut, viewEvents, viewRun, _, _, viewTrace⟩ := aead_serial call.proofView
  have viewRights : Crypto.HMACSHA256.ARM64.ScopedPermissions call.scope call.proofView.cpu.mem := blocksView_arm
  have owned : ∀ e ∈ events, CallAccess call.scope (observedAccessEvent e) := by
    rw [trace.public call.view_public viewTrace]
    exact viewRun.borrowed_accesses viewRights
  obtain ⟨out, execution, hardware, frame⟩ := run.scheduled_with_accesses env owned 0 call.cpu rfl (fun _ _ => rfl)
  have abi := modeled_abi_from_saved run.abi_fields result.stack result.saved
  have status := congrArg (fun s : Arm64.State => s.readReg64 .x0) hardware
  simp only [projection_read64] at status
  refine ⟨out, events, execution, bound, ⟨(congrArg Arm64.State.status hardware).symm.trans result.running,
    (congrArg Arm64.State.pc hardware).symm.trans result.returns,
    modeled_abi_of_projection _ _ _ _ rfl hardware abi, result.status.trans (congrArg (some ∘ BitVec.toNat) status), ?_, ?_⟩,
    trace, owned⟩
  · intro value h
    obtain ⟨layout, encoded⟩ := result.output value h
    refine ⟨layout, encoded.preserved layout (mode.reference_capacity call.key call.nonce call.text call.aad call.capacity h).le call.outputExtent ?_⟩
    intro p owned
    exact (frame p (.inr (.inr owned))).symm
  · intro p owned exterior untouched
    exact (frame p owned).symm.trans (result.frame p (caller_outside_delta _ call.stackExtent p exterior) untouched)

end Crypto.Poly1305.ARM64
