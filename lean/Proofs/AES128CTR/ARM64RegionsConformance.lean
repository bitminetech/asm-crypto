import Proofs.AES128CTR.ARM64WrapperSuccessRegions

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation BorrowEnvironment CPUProjection SameCellsOn projection_read64)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.HMACSHA256 (stackRegion_valid regionSlice_inside)
open Crypto.ChaCha20 (atByte)
open Crypto.Reference (AES128Schedule aes128CtrXor)
open Crypto.Poly1305.ARM64 (localInstruction)

set_option maxRecDepth 8192 in
theorem ctr_xor_of_regions (base : BitVec 64) (s : Arm64.State) (regions : CtrXorRegions s)
    (schedule : AES128Schedule) (input : ByteArray)
    (keys : ∀ (r : Fin 11) (b : Fin 4), blockInPlanes (planeFrom (ctrXorEntry s) (ctrKeySlot (ctrXorEntry s) r)) b =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) schedule r.val (by omega))
    (length : input.size = (s.readReg64 .x4).toNat)
    (encoded : ∀ i (within : i < input.size), s.mem.read8 (atByte (s.readReg64 .x2) i) = input[i].toBitVec)
    (pc : s.pc = CtrRoutine.xor.address base) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    let out := executeCtrXor s
    let expected := aes128CtrXor schedule (readCounter s.mem (s.readReg64 .x1)).block input (xorModeArgument s)
    ScopedReturn base scope s out (ctrXorEvents s) ∧
      (ctrXorEvents s).length ≤ ctrXorBudget (s.readReg64 .x4).toNat ∧
      (∀ i (within : i < input.size), out.mem.read8 (atByte (s.readReg64 .x3) i) =
        (expected[i]'(by rwa [Crypto.Reference.aes128CtrXor_size])).toBitVec) ∧
      (∀ p, ¬(ctrXorStackRegion s).Contains p → ¬(ctrXorTargetRegion s).Contains p → out.mem.cells p = s.mem.cells p) := by
  have access := ctr_xor_access_of_regions base s regions pc live code literals
  let proved : CtrXorAccess s schedule := ⟨access, keys⟩
  have run := ctr_xor_native_observed base s access pc live code
  obtain ⟨returns, stack, running, _, saved⟩ := ctr_xor_registers s schedule proved
  refine ⟨⟨run, run.borrowed_accesses permissions, ⟨returns, stack, running.trans live, saved⟩⟩,
    ctr_xor_event_bound s access, ctr_xor_payload_ref s schedule input proved length encoded, ?_⟩
  intro p outsideStack outsideOutput
  have outside := xor_outside_regions s p access regions outsideStack outsideOutput
  exact ctr_xor_cells s schedule proved p outside.saved outside.stack outside.output

def wrapperRejectionEvents (s : Arm64.State) : List InstructionObservation :=
  ctrRejectionEvents s.pc s.sp (s.readReg64 .lr) (s.readReg64 .x2) (s.readReg64 .x3)
    (outputCapacity s).toNat (inputCount s).toNat

private theorem reject_operations_admitted (underHeader : Bool) :
    (rejectPath underHeader).all localInstruction = true := by
  cases underHeader <;> decide +kernel

private theorem reject_path_length (underHeader : Bool) :
    (rejectPath underHeader).length = (if underHeader then 25 else 27) := by
  cases underHeader <;> decide +kernel

set_option maxRecDepth 8192 in
theorem wrapper_rejection_observed_of_regions (base : BitVec 64) (s : Arm64.State)
    {inputExtent outputExtent : Nat} (regions : WrapperEntryRegions s inputExtent outputExtent)
    (short : (outputCapacity s).toNat < 24 + (inputCount s).toNat)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running) (code : CtrCodeLoaded base s.mem)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    ScopedReturn base scope s (rejectExecution s) (wrapperRejectionEvents s) ∧
      (wrapperRejectionEvents s).length = (if (outputCapacity s).toNat < 24 then 25 else 27) ∧
      (rejectExecution s).readReg64 .x0 = 1#64 ∧
      (∀ p, ¬(wrapperSavedRegion s).Contains p → (rejectExecution s).mem.cells p = s.mem.cells p) := by
  let address := CtrRoutine.wrapper.address base
  have access := rejection_access_of_regions regions
  have replay := ctr_rejection_public_trace address s access short pc live (code .wrapper)
  have run : CtrNativeRun base s (wrapperRejectionEvents s) (rejectExecution s) :=
    CtrNativeRun.of_replay (routine := .wrapper) replay (reject_operations_admitted _)
  obtain ⟨_, status, returns, stack, running, _, saved, frame⟩ := reject_execution_effect s access short
  refine ⟨⟨run, run.borrowed_accesses permissions, ⟨returns, stack, running.trans live, saved⟩⟩, ?_, status, ?_⟩
  · have length := replay.decoded_events
    change wrapperRejectionEvents s = _ at length
    rw [length, Crypto.HMACSHA256.ARM64.decodedEvents_length, reject_path_length]
    split <;> simp_all
  · intro p outside
    have valid : (wrapperSavedRegion s).Valid := stackRegion_valid _ _ (by have := regions.available; omega)
    exact frame p (Crypto.ARM64.Imported.caller_outside_delta _ valid p outside)

theorem ScopedReturn.scheduled {scope : BorrowScope} {base : BitVec 64} {s serial : Arm64.State}
    {events : List InstructionObservation} (run : ScopedReturn base scope s serial events)
    (permissions : Crypto.HMACSHA256.ARM64.ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) :
    ∃ out, CtrSchedule base env 0 s events out ∧ NativeReturn s out ∧
      CPUProjection serial = CPUProjection out ∧ SameCellsOn scope.protected serial.mem out.mem := by
  obtain ⟨out, executing, projected, cells⟩ := run.run.scheduled env permissions 0 s rfl (fun _ _ => rfl)
  have reg (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun t : Arm64.State => t.readReg64 r) projected).symm
  have pc : out.pc = serial.pc := (congrArg Arm64.State.pc projected).symm
  have stack : out.sp = serial.sp := (congrArg Arm64.State.sp projected).symm
  have status : out.status = serial.status := (congrArg Arm64.State.status projected).symm
  exact ⟨out, executing, ⟨pc.trans run.returns.pc, stack.trans run.returns.stack, status.trans run.returns.running,
    fun i => (reg _).trans (run.returns.saved i)⟩, projected, cells⟩

end Crypto.AES128CTR.ARM64
