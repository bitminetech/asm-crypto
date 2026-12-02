import Proofs.AES128CTR.ARM64WrapperReplay
import Proofs.AES128CTR.ARM64Scheduling

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister)
open Crypto.Reference (AES128Key AES128Schedule aes128CtrXor aes128Expand)
open EthLib.Cryptography.Aes (Block)

structure NativeReturn (s out : Arm64.State) : Prop where
  pc : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  running : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

structure ScopedReturn (base : BitVec 64) (scope : BorrowScope) (s out : Arm64.State)
    (events : List InstructionObservation) : Prop where
  run : CtrNativeRun base s events out
  access : ∀ event ∈ events, CallAccess scope (observedAccessEvent event)
  returns : NativeReturn s out

theorem ctr_xor_native_ref (base : BitVec 64) (s : Arm64.State) (schedule : AES128Schedule) (input : ByteArray)
    (access : CtrXorAccess s schedule) (length : input.size = (s.readReg64 .x4).toNat)
    (encoded : ∀ (i : Nat) (inside : i < input.size), s.mem.read8 (atByte (s.readReg64 .x2) i) = input[i].toBitVec)
    (pc : s.pc = CtrRoutine.xor.address base) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    let out := executeCtrXor s
    let result := aes128CtrXor schedule (readCounter s.mem (s.readReg64 .x1)).block input (xorModeArgument s)
    ∃ events : List InstructionObservation, ScopedReturn base scope s out events ∧
      (∀ (i : Nat) (within : i < input.size), out.mem.read8 (atByte (s.readReg64 .x3) i) =
        (result[i]'(by rwa [Crypto.Reference.aes128CtrXor_size])).toBitVec) ∧
      (∀ p, OutsideHelperWrites s p → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨events, run⟩ := ctr_xor_native_replay base s access.toCtrXorCallAccess pc live loaded
  obtain ⟨returns, stack, running, _, saved⟩ := ctr_xor_registers s schedule access
  refine ⟨events, ⟨run, run.borrowed_accesses permissions, ⟨returns, stack, running.trans live, saved⟩⟩,
    ctr_xor_payload_ref s schedule input access length encoded, ?_⟩
  intro p outside
  exact ctr_xor_cells s schedule access p outside.saved outside.stack outside.output

theorem ctr_wrapper_success_native_ref (base : BitVec 64) (s : Arm64.State)
    (key : AES128Key) (counter : Block) (input : ByteArray) (access : WrapperSuccessAccess s)
    (header : WrapperHeaderAccess s) (room : 24 + (inputCount s).toNat ≤ (outputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.readReg64 .x0) i.val) = key[i].toBitVec)
    (inputBytes : WrapperInput s counter input)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    let out := executeCtrSuccess s
    let result := aes128CtrXor (aes128Expand key) counter input .full
    ∃ events : List InstructionObservation, ScopedReturn base scope s out events ∧ out.readReg64 .x0 = 0#64 ∧
      out.mem.read64 (s.readReg64 .x3) = outputCapacity s ∧
      out.mem.read64 (s.readReg64 .x3 + 8#64) = 24#64 ∧
      out.mem.read64 (s.readReg64 .x3 + 16#64) = inputCount s ∧
      (∀ (i : Nat) (within : i < input.size), out.mem.read8 (atByte (s.readReg64 .x3 + 24#64) i) =
        (result[i]'(by rwa [Crypto.Reference.aes128CtrXor_size])).toBitVec) ∧
      (∀ p, 96 ≤ (p - savedFrame s).toNat → OutsideWrapperCalls s p → OutsideHelperWrites (wrapperXorSite s) p →
        out.mem.cells p = s.mem.cells p) := by
  obtain ⟨events, run⟩ := ctr_wrapper_success_replay base s key access room encoded pc live loaded
  obtain ⟨status, returns, stack, running, _, saved⟩ := ctr_success_registers s key access room encoded
  obtain ⟨capacity, offset, count⟩ := ctr_success_headers s key access header room encoded
  exact ⟨events, ⟨run, run.borrowed_accesses permissions, ⟨returns, stack, running.trans live, saved⟩⟩,
    status, capacity, offset, count, ctr_success_payload_ref s key counter input access room encoded inputBytes,
    ctr_success_preserves_cell s key access room encoded⟩

theorem ctr_wrapper_reject_native_ref (base : BitVec 64) (s : Arm64.State) (access : RejectionAccess s)
    (short : (outputCapacity s).toNat < 24 + (inputCount s).toNat)
    (pc : s.pc = CtrRoutine.wrapper.address base) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    let out := rejectExecution s
    ∃ events : List InstructionObservation, ScopedReturn base scope s out events ∧ out.readReg64 .x0 = 1#64 ∧
      (∀ p, 96 ≤ (p - savedFrame s).toNat → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨events, run⟩ := ctr_wrapper_rejection_replay base s access short pc live loaded
  obtain ⟨_, status, returns, stack, running, _, saved, frame⟩ := reject_execution_effect s access short
  exact ⟨events, ⟨run, run.borrowed_accesses permissions, ⟨returns, stack, running.trans live, saved⟩⟩, status, frame⟩

end Crypto.AES128CTR.ARM64
