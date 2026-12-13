import Proofs.HMACSHA256.ARM64ScalarKeyBorrow
import Proofs.HMACSHA256.ARM64AcceleratedKeySchedule
import Proofs.ARM64.ImportedScheduledGuarantees

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

theorem scalar_key_long_scheduled (os : System) (base : Addr)
    (s : Crypto.ARM64.CallFrame.State) (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : ProfileKeyCaller false os base s.cpu input extent authority) (long : 64 < input.bytes.size)
    (env : BorrowEnvironment (profileKeyScope false os base s.cpu extent) (fun _ => True)) (tick : Nat) :
    let scope := profileKeyScope false os base s.cpu extent
    let helper := programAt (armKey os false) base
    let target := relocatedKeyTarget os false base
    let words := wholeCallCode (BitVec.ofNat 64 input.bytes.size)
    ∃ (tested shaStart actualEntry actualAfter : Arm64.State) (serialAfter out : Crypto.ARM64.CallFrame.State)
        (frontTrace hash suffix : List InstructionObservation),
      tested.pc = base + 0x74#64 ∧ tested.sp = s.cpu.sp - 96#64 ∧
      tested.readReg64 .x0 = s.cpu.readReg64 .x0 ∧ tested.readReg64 .x1 = s.cpu.readReg64 .x1 ∧
      shaStart = relocatedKeyCall os false base tested ∧ CallerEntry target shaStart input extent ∧
      ShaCallResult target shaStart serialAfter.cpu input hash ∧
      Crypto.ARM64.CallFrame.FramedReturn target (512 + 4000 * ((input.bytes.size + 8) / 64 + 1))
        ⟨shaStart, s.fpcr⟩ serialAfter ∧
      frontTrace = acceleratedKeyLongPrefix base s.cpu ++ [profileKeyBLTrace false os base (s.cpu.sp - 96#64)] ∧
      suffix = acceleratedKeyReturnTrace base s.cpu ∧ frontTrace.length = 15 ∧ suffix.length = 7 ∧
      RoutineScheduledSteps helper env tick s.cpu frontTrace actualEntry ∧
      ScheduledWords env target (tick + frontTrace.length) words actualEntry actualAfter hash ∧
      RoutineScheduledSteps helper env (tick + frontTrace.length + hash.length) actualAfter suffix out.cpu ∧
      (∀ e ∈ frontTrace ++ hash ++ suffix, CallAccess scope (observedAccessEvent e)) ∧
      AcceleratedKeyResult s out input ∧ ProfileKeyFrameResult false os base extent s.cpu out.cpu := by
  obtain ⟨tested, _, after, serial, front, suffix, hash, pre, frontLen, rfl, branch, stk, src, dst, _,
    rfl, entry, transfer, executed, framed, following, suffixLen, rfl, outSP, outPC, live,
    status, fpcr, saved, x18, vectors, fpsr, tls, bytes, fullFrame⟩ :=
    scalar_key_long_first_return os base s input extent authority caller long
  let target := relocatedKeyTarget os false base
  let call := relocatedKeyCall os false base tested
  let scope := profileKeyScope false os base s.cpu extent
  let words := wholeCallCode (BitVec.ofNat 64 input.bytes.size)
  let frontTrace := acceleratedKeyLongPrefix base s.cpu ++ [profileKeyBLTrace false os base (s.cpu.sp - 96#64)]
  have preOwned := profile_key_long_prefix_owned false os base s.cpu tested input extent authority caller pre
  have blOwned := profile_key_bl_owned false os base s.cpu tested extent stk caller.keyValid transfer
  have retOwned := profile_key_return_owned false os base s.cpu after.cpu serial.cpu input extent authority caller following
  have allBefore : RoutineLocalSteps (programAt (armKey os false) base) s.cpu frontTrace call := by
    unfold frontTrace
    rw [← stk]
    exact pre.append transfer
  have beforeOwned (e : InstructionObservation) (he : e ∈ frontTrace) : CallAccess scope (observedAccessEvent e) := by
    rcases List.mem_append.mp he with front | jump
    · exact preOwned e front
    · rw [List.mem_singleton.mp jump]
      exact blOwned
  have hashOwned := scalar_sha_borrowed os base s.cpu tested input extent authority caller stk src dst entry after.cpu hash executed
  obtain ⟨actualEntry, scheduledPre, preCPU, preCells⟩ :=
    allBefore.schedule env beforeOwned entry.running tick s.cpu rfl (fun _ _ => rfl)
  have raw := fetch_observed_raw_execution words call after.cpu hash executed.trace
  have path := whole_call_staticPath target call input.bytes (caller_entry_inputs _ _ _ _ entry)
    after.cpu raw executed.running
  have code (i : Nat) (hi : i < (program target).code.length) : scope.protected (target + BitVec.ofNat 64 i) := by
    rw [program_code_length] at hi
    exact .inl (.inr (.inr (caller_region_contains_offset _ caller.shaValid i hi)))
  have protectedAccess : ProtectedPath scope.protected words call := by
    apply protectedPath_of_observations _ _ _ _ _ executed.trace
    intro e member access present i bound
    have owned := hashOwned e member
    cases kind : access.write
    · exact owned.1 _ (.inr ⟨access, present, kind, i, bound, rfl⟩)
    · exact .inr (owned.2.1 _ ⟨access, present, kind, i, bound, rfl⟩)
  obtain ⟨actualAfter, scheduledHash, hashCPU, hashCells, _⟩ := schedule_serial_observed env
    always_enabled_cpu_invariant target code words (tick + frontTrace.length) call after.cpu actualEntry hash
    preCPU preCells entry.loaded (whole_call_permitted _) path raw executed.running
    (enabled_true_path _ _ _ raw) protectedAccess executed.trace
  obtain ⟨actual, scheduledReturn, finalCPU, finalCells⟩ :=
    following.schedule env retOwned live (tick + frontTrace.length + hash.length) actualAfter hashCPU hashCells
  have serialResult : AcceleratedKeyResult s serial input :=
    ⟨outSP, outPC, live, status, fpcr, x18, (fun r _ _ => congrArg (fun vf => vf.read r) vectors), fpsr, tls, saved, bytes⟩
  refine ⟨tested, call, actualEntry, actualAfter, after, ⟨actual, serial.fpcr⟩, frontTrace, hash, _, branch, stk, src, dst,
    rfl, entry, executed, framed, rfl, rfl, ?_, suffixLen, scheduledPre, scheduledHash, scheduledReturn, ?_,
    serialResult.resume caller finalCPU finalCells rfl, profile_key_frame_resume fullFrame finalCells⟩
  · simp only [frontTrace, List.length_append, List.length_singleton, frontLen]
  · intro e member
    rcases List.mem_append.mp member with first | ret
    · rcases List.mem_append.mp first with pre | h
      · exact beforeOwned e pre
      · exact hashOwned e h
    · exact retOwned e ret

end Crypto.HMACSHA256.ARM64
