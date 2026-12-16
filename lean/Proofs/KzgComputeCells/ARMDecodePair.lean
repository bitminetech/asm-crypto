import Proofs.KzgComputeCells.ARMDual

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2300000

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (restoreCode savedRegister frameMem read64_eq_of_cells writeWords_word)
open Crypto.Kzg.FrPow.ARM64 (Restoration restore_effect)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.ARM64.Linked (LinkedSchedule LinkedExecution)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_read8 restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.Kzg.FrFromBytes.ARM64 (encode)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open private wrapper_abi from Proofs.KzgBlobToPoly.ARMFinish
open private entry_serial from Proofs.KzgBlobToPoly.ARMLoopTrace
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem serial_continue {base : Word} (c : Invocation base)
    {stop : State} {middle : List InstructionObservation}
    (work : LoopResult c (entered c.cpu) stop 0 middle) :
    SerialResult c (returned stop) (decodedEvents enter c.cpu ++ middle ++ decodedEvents leave stop) := by
  have exitReady := return_grants work.exit work.output
  obtain ⟨pc, stack, memory, status, _, saved⟩ := restore_effect exitReady
  have live : (returned stop).status = .Running := status.trans work.exit.live
  obtain ⟨tail, replay, epilogue⟩ := wrapper_fragment fragments_checked.2.2.2.2.2.2.2
    work.exit.pc (work.output.resources.loaded .wrapper) live
  have entryFrame : RegisterFrame platformRegisters c.cpu (entered c.cpu) :=
    (enter_effect c) ▸ decoded_register_frame _ enter _ (by decide +kernel)
  have exitFrame : RegisterFrame platformRegisters stop (returned stop) :=
    decoded_register_frame _ leave _ (by decide +kernel)
  have statusFrame : RegisterFrame (fun i => i == 0) stop (returned stop) :=
    decoded_register_frame _ leave _ (by decide +kernel)
  have ep := (entry_serial c).append work.path
  rw [replay.decoded_events] at epilogue
  refine ⟨ep.append epilogue, ?_, (statusFrame.regs 0#5 (by decide)).trans work.status, work.output.with_memory memory,
    pc, live, wrapper_abi _ _ ((entryFrame.trans work.platform).trans exitFrame) stack saved⟩
  have front : (decodedEvents enter c.cpu).length = 11 := rfl
  have back : (decodedEvents leave stop).length = 7 := rfl
  rw [List.length_append,List.length_append,front,back]
  have budget := work.budget
  omega

theorem serial_pair {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    ∃ x y events, SerialResult c x events ∧ SerialResult d y events := by
  obtain ⟨a,b,es,left,right⟩ := decoder_pair same (initialized c) (initialized d)
    (progress_start c (entry_serial c))
    (progress_start d (entry_serial d)) (Nat.zero_le _)
  have l := serial_continue c left
  have r := serial_continue d right
  rw [← entry_matched same,← leave_matched same left.exit right.exit left.output right.output] at r
  exact ⟨_,_,_,l,r⟩

theorem decode_schedule {base : Word} (c : Invocation base) (env : c.Environment)
    {last : State} {events : List InstructionObservation} (ran : SerialResult c.borrowed last events) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
      events.length ≤ 276 * c.n + 21 ∧ Result c out ∧
      ∀ item ∈ events, CallAccess (scope base c.cpu c.n) (observedAccessEvent item) := by
  obtain ⟨physical, out, path, exactView, cpu, cells, frame, allowed⟩ := restore_schedule c env ran.path
  have regs (r : Arm64.Reg) : out.readReg64 r = last.readReg64 r := by
    rw [exactView]
    simpa only [projection_read64] using (congrArg (fun u : State => u.readReg64 r) cpu).symm
  have outcome := borrowed_inputs c
  have result : Result c out := by
    refine ⟨(regs _).trans (ran.status.trans (congrArg BlobToPoly.status outcome)), ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro i inside
      have hi := Nat.lt_of_lt_of_le inside (outputs_bounded c)
      have keep := read_limbs_same (value_valid c.outputValid hi) (by change 32 ≤ 32; decide)
        (fun p h => (cells p (.inr (.inr (value_inside c.outputValid hi p h)))).symm)
      change some (encode (readLimbs out.mem (valueArea (c.cpu.readReg64 .x2) c.n i).base)) = _
      rw [keep, ← Parser.readLimbs_view (scope base c.cpu c.n), ← show last.mem = restrictMem _ physical.mem from congrArg State.mem exactView]
      have outEq : outputs c.borrowed = outputs c := congrArg writtenPrefix outcome
      rw [← outEq] at inside ⊢
      exact ran.output.filled i inside
    · intro i after hi p held
      have selected : (scope base c.cpu c.n).exclusive p := .inr (value_inside c.outputValid hi p held)
      have outEq : outputs c.borrowed = outputs c := congrArg writtenPrefix outcome
      rw [← outEq] at after
      have kept := ran.output.untouchedOutput i after hi p held
      rw [exactView] at kept
      change (restrictMem _ physical.mem).cells p = (restrictMem _ c.cpu.mem).cells p at kept
      simp only [Parser.cells_view_exclusive _ _ _ selected] at kept
      exact (cells p (.inr selected)).symm.trans kept
    · intro p held outside
      exact (cells p held).symm.trans (frame p outside)
    · exact (congrArg State.pc cpu).symm.trans ((congrArg State.pc exactView).symm.trans ran.returned)
    · exact (congrArg State.status cpu).symm.trans ((congrArg State.status exactView).symm.trans ran.live)
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · funext i
        exact (regs _).trans (congrFun ran.abi.nonvolatile i)
      · exact (congrArg State.sp cpu).symm.trans ((congrArg State.sp exactView).symm.trans ran.abi.stack)
      · exact (congrArg State.vregs cpu).symm.trans ((congrArg State.vregs exactView).symm.trans ran.abi.vectors)
      · exact (congrArg State.fpsr cpu).symm.trans ((congrArg State.fpsr exactView).symm.trans ran.abi.fpsr)
      · exact (congrArg State.tpidrEl0 cpu).symm.trans ((congrArg State.tpidrEl0 exactView).symm.trans ran.abi.threadPointer)
  exact ⟨out, path, ran.bounded, result, allowed⟩

#print axioms serial_pair
#print axioms decode_schedule
end Crypto.Kzg.BlobToPoly.ARM64
