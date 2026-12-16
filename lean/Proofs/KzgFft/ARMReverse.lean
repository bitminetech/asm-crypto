import Proofs.KzgBitReversal.ARM64Equal
import Proofs.KzgFft.ARMReplay
import Proofs.KzgFft.Iteration

namespace Crypto.KzgBitReversal.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.KzgCellIndices.ARM64 (replay_observations)

open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.KzgCellIndices.ARM64 (observations_append)

open Crypto.ARM64.Linked (LinkedExecution Operation PureOperation)
open Crypto.Kzg.BatchInverse (Outside)

private theorem native_reversal {Image : Type} {imageAt : Image → Arm64.Program} {r : Image}
    {s t : Arm64.State} {ops : List Arm64.Instr} {events}
    (path : Replay (imageAt r) s ops events t) (ok : ops.all allowedInstruction = true) :
    LinkedExecution imageAt s events t := by
  induction path with
  | nil s h => exact .nil s h
  | @step s t i ops e live site fetch _ ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have form : Operation i := by
      rcases allowed_cases ok.1 with basic | rfl
      · exact .localStep basic
      · exact .pure (PureOperation.variableShiftRight64 _ _ _)
    exact .step (routine := r) form live site fetch (ih ok.2)

private theorem Invocation.fftInputGrant {base : Address} (call : Invocation base) (r : Arm64.Reg)
    (input : r ∈ [Arm64.Reg.x1, Arm64.Reg.x2]) :
    call.cpu.mem.canRead (call.cpu.readReg64 r) 8 = true := by
  have grant := caller_region_read _ _ (call.inputValid r input) (call.inputRead r input) 0 8 (by change 8 ≤ 8; omega)
  simpa [inputRegion] using grant

private noncomputable def Invocation.fftClipped {base : Address} (call : Invocation base) : Invocation base := by
  let sc := call.borrow
  refine { call with
    cpu := view sc call.cpu
    imageLoaded := ?_
    inputRead := ?_
    lengthArg := ?_
    sizeArg := ?_
    readable := ?_
    writable := ?_ }
  · apply code_view call.imageLoaded
    intro i hi
    have size : (image base).code.length = 104 := by change (image 0).code.length = 104; decide +kernel
    rw [size] at hi
    exact .inl (.inl (caller_region_contains_offset _ call.codeValid i hi))
  · intro r input p inside
    apply restrict_byte_read (sc := sc) _ (call.inputRead r input p inside)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at input
    exact .inl (input.elim (fun h => .inr (.inl (h ▸ inside))) (fun h => .inr (.inr (h ▸ inside))))
  · exact (restricted_read64 _ _ _).trans call.lengthArg
  · exact (restricted_read64 _ _ _).trans call.sizeArg
  · exact fun p h => restrict_byte_read (.inr h) (call.readable p h)
  · exact fun p h => restrict_byte_write h (call.writable p h)

private theorem fftReplays {base : Address} (call : Invocation base) :
    ∃ (first body : List InstructionObservation) (serial : Arm64.State),
      Replay (image base) call.cpu prepareInputs first (entered call.cpu) ∧
      Replay (image base) (entered call.cpu) (invocationCode call.bits call.stride) body serial ∧
      SerialResult call.bits call.stride (entered call.cpu) serial ∧
      first ++ body = physicalTrace call := by
  have n := call.fftInputGrant .x1 (by simp)
  have stride := call.fftInputGrant .x2 (by simp)
  obtain ⟨first, enterPath⟩ := enter_replay call.cpu call.pc call.live call.imageLoaded n stride
  obtain ⟨state, order, bytes, link⟩ := enter_registers call.cpu
  have index : (entered call.cpu).pc = base + 8 := by rw [entered, call.pc]; rfl
  have live : (entered call.cpu).status = .Running := call.live
  have localGrants : arenaGrants ((entered call.cpu).readReg64 .x0) call.bits call.stride
      (entered call.cpu).mem := by rw [state]; exact call.grants
  obtain ⟨body, replay⟩ := invocation_replay call.bits call.stride (entered call.cpu) index
    call.imageLoaded live call.bitsPositive call.bitsFit call.multiple call.extentFits
    (bytes.trans call.sizeArg) (order.trans call.lengthArg) localGrants
  have effect := serial_call call.bits call.stride (entered call.cpu)
    call.bitsPositive call.bitsFit call.multiple call.extentFits
    (bytes.trans call.sizeArg) (order.trans call.lengthArg) localGrants
  refine ⟨first, body, _, enterPath, replay, effect, ?_⟩
  rw [replay_observations enterPath, enter_trace call.cpu n stride, replay_observations replay,
    invocation_observes call.bits call.stride (entered call.cpu) live call.bitsPositive call.bitsFit
      call.multiple call.extentFits (bytes.trans call.sizeArg) (order.trans call.lengthArg) localGrants,
    state, link]
  rfl

private theorem fftOutcome {prog start code events out} (run : Replay prog start code events out) :
    out = runDecoded code start := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => exact ih


structure NativeResult {base : Address} (call : Invocation base) (out : Arm64.State) : Prop where
  entriesEq : entries (bits := call.bits) (stride := call.stride) (call.cpu.readReg64 .x0) out.mem.read8 =
    reference (entries (call.cpu.readReg64 .x0) call.cpu.mem.read8)
  outside : Outside (arena (call.cpu.readReg64 .x0) call.bits call.stride) call.cpu.mem out.mem
  returns : out.pc = call.cpu.readReg64 .lr
  stack : out.sp = call.cpu.sp
  live : out.status = .Running
  abi : RegisterFrame nativeSaved call.cpu out

theorem reversal_result {base : Address} (call : Invocation base)
    {Image : Type} {imageAt : Image → Arm64.Program} {r : Image} (entry : imageAt r = image base) :
    ∃ out, LinkedExecution imageAt call.cpu (physicalTrace call) out ∧
      (physicalTrace call).length ≤ stepBound call.bits call.stride ∧ NativeResult call out := by
  let narrow := call.fftClipped
  obtain ⟨first, body, serial, enterPath, scan, effect, trace⟩ := fftReplays call
  obtain ⟨smallFirst, smallBody, _, smallPrefix, smallScan, _, smallTrace⟩ := fftReplays narrow
  obtain ⟨scanAllowed, scanFrame⟩ := invocation_allowed call.bits call.stride
  have prefixAllowed : prepareInputs.all allowedInstruction = true := by decide +kernel
  have prefixFrame : prepareInputs.all frameInstruction = true := by decide +kernel
  have allowed : (prepareInputs ++ invocationCode call.bits call.stride).all allowedInstruction = true := by
    simp [prefixAllowed, scanAllowed]
  have same : first ++ body = smallFirst ++ smallBody := trace.trans smallTrace.symm
  have ownership : ∀ e ∈ first ++ body, CallAccess call.borrow (observedAccessEvent e) := by
    rw [same]
    exact borrowed_accesses (smallPrefix.append smallScan) allowed (view_scoped _ _)

  have prepared := decoded_frame prepareInputs call.cpu prefixFrame
  rw [enter_effect call.cpu (call.fftInputGrant .x1 (by simp)) (call.fftInputGrant .x2 (by simp))] at prepared
  have abi := prepared.trans (decoded_frame (invocationCode call.bits call.stride) (entered call.cpu) scanFrame)
  rw [← fftOutcome scan] at abi
  obtain ⟨state, _, _, link⟩ := enter_registers call.cpu
  have result := effect.result
  rw [state] at result
  refine ⟨serial,?_,?_,result,?_,effect.returns.trans link,effect.stack,effect.live.trans call.live,abi⟩
  · rw [← trace]
    have replay := enterPath.append scan
    rw [← entry] at replay
    exact native_reversal replay allowed
  · rw [← trace,List.length_append,enterPath.event_count,scan.event_count]
    have bound := invocation_bound call.bits call.stride
    change 2 + _ ≤ _
    unfold stepBound
    omega
  · intro p outside
    exact replay_outside scan (invocation_sites call.bits call.stride) p
      (fun e seen write => outside ((ownership e (List.mem_append_right first seen)).2.1 p write))

theorem reversal_pair {base : Address} (a b : Invocation base)
    {Image : Type} {imageAt : Image → Arm64.Program} {r : Image} (entry : imageAt r = image base)
    (stack : a.cpu.sp = b.cpu.sp) (state : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0)
    (order : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1) (stride : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2)
    (link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr) (bits : a.bits = b.bits) (size : a.stride = b.stride) :
    ∃ s t events, LinkedExecution imageAt a.cpu events s ∧ LinkedExecution imageAt b.cpu events t ∧
      events.length ≤ stepBound a.bits a.stride ∧ NativeResult a s ∧ NativeResult b t := by
  obtain ⟨s,left,bound,first⟩ := reversal_result a entry
  obtain ⟨t,right,_,second⟩ := reversal_result b entry
  have trace : physicalTrace a = physicalTrace b := by
    rw [physicalTrace,physicalTrace,a.pc,b.pc,stack,state,order,stride,link,bits,size]
  rw [← trace] at right
  exact ⟨s,t,_,left,right,bound,first,second⟩

#print axioms reversal_result
#print axioms reversal_pair
end Crypto.KzgBitReversal.ARM64
