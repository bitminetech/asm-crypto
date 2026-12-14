import Proofs.KzgChallenge.ARMReject
import Proofs.KzgChallenge.ARMReturn
import Proofs.ARM64.ImportedSerialContract
import Proofs.KzgFrFromDigest.ARMTrace

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.HMACSHA256.ARM64 (restoreCode savedRegister)
open Crypto.Kzg.FrInverse.ARM64 (Restoration restore_effect)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)

def stepBound : Nat := 8234000

structure Result {image : Image} {base : Word} (c : Invocation image base) (out : State) : Prop where
  success : out.readReg64 .x0 = 0#64
  value : encode (readLimbs out.mem (resultRegion c.cpu).base) = referenceBytes c.blob c.commitment
  returned : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope image base c.cpu).protected p → ¬(scope image base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem saved_index (i : Fin 13) (not18 : i.val ≠ 0) :
    ∃ j : Fin 12, savedRegister j.val = .gpr (BitVec.ofNat 5 (18 + i.val)) := by
  let n : Nat := if i.val = 11 then 0 else if i.val = 12 then 1 else i.val + 1
  have small : n < 12 := by
    unfold n
    split
    · decide
    split
    · decide
    have := i.isLt
    omega
  refine ⟨⟨n, small⟩, ?_⟩
  have below := i.isLt
  by_cases lr : i.val = 12
  · simp [n, lr, savedRegister, Arm64.Reg.lr]
  by_cases fp : i.val = 11
  · simp [n, fp, savedRegister, Arm64.Reg.x29]
  have positive : i.val + 1 ≠ 0 := by omega
  have above : i.val + 1 ≠ 1 := by omega
  have offset : 17 + (i.val + 1) = 18 + i.val := by omega
  simp only [n, fp, lr, if_false, savedRegister, positive, above, offset]

theorem finish_platform {image : Image} {base : Word} {c : Invocation image base}
    {outBlob hashed out : State} {head hashEvents wrapper body : List InstructionObservation}
    {h : HashPath c outBlob hashed head hashEvents} (run : BeforeReturn h out wrapper body) :
    RegisterFrame keepPlatformRegister c.cpu (runDecoded (restoreCode 96#64) (returnStart out)) := by
  have a := h.preparePlatform.trans (abi_platform _ _ h.result.abi)
  have b := wrapper_fragment_platform .digestArgs hashed
  change RegisterFrame keepPlatformRegister hashed (runDecoded (callArguments .x19) hashed) at b
  rw [argument_effect hashed .x19 (.inr rfl)] at b
  have k := call_platform image base .digest (argumentState hashed .x19)
  have d := abi_platform _ _ (Digest.result_control run.digestRun).2.2
  have br := wrapper_fragment_platform .leaveSuccess out
  exact (((((a.trans b).trans k).trans d).trans br).trans (wrapper_fragment_platform .exit (returnStart out)))

set_option maxHeartbeats 6000000 in
theorem finish_run {image : Image} {base : Word} {c : Invocation image base}
    {outBlob hashed before : State} {head hashEvents wrapper child : List InstructionObservation}
    {h : HashPath c outBlob hashed head hashEvents} (run : BeforeReturn h before wrapper child) :
    let trace := (((head ++ hashEvents) ++ wrapper) ++ child) ++
      returnEvents before
    ∃ out, LinkedExecution (text image base) c.cpu trace out ∧ trace.length ≤ stepBound ∧ Result c out := by
  dsimp only
  have initial := (h.prepare.append h.hash).append run.wrapperPath
  have ran := initial.append run.calleePath
  let start := returnStart before
  let out := runDecoded (restoreCode 96#64) start
  have restored := start_restoration (restoration_ready run)
  obtain ⟨pc, stack, mem, live, restores⟩ := restore_effect restored
  have running : out.status = .Running := live.trans run.live
  have tailLen : (returnEvents before).length = 8 := by
    simp only [returnEvents, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl
  have branch := fragment_observed image base .leaveSuccess before run.returned
    (ran.keeps_code (c.load .wrapper)) run.live
  have atRestore : start.pc = base + 204#64 := by
    rw [show start = returnStart before from rfl, returnStart_pc, run.returned, BitVec.add_assoc]
    rfl
  have rets := fragment_observed image base .exit start atRestore
    (branch.keeps_code (ran.keeps_code (c.load .wrapper))) running
  have linked := ran.append (branch.append rets)
  have status : out.readReg64 .x0 = 0#64 := by
    unfold out
    rw [Crypto.HMACSHA256.ARM64.return_code start _ restored.aligned restored.readable, Qualified.restore_status]
    exact run.digestRun.result.success
  have registers := finish_platform run
  have abi : ModeledCPUABI c.cpu out := by
    refine ⟨?_, stack, registers.vectors, registers.fpsr, registers.threadPointer⟩
    funext i
    unfold nonvolatile
    by_cases x18 : i.val = 0
    · change out.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) = _
      rw [x18]
      exact registers.regs 18#5 (by decide)
    · obtain ⟨j, reg⟩ := saved_index i x18
      change out.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
        c.cpu.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))
      rw [← reg]
      exact restores j
  have wrapperCount : wrapper.length = 4 := by
    -- The caller fragment is three argument instructions and one direct call.
    exact run.wrapperLength
  have hashCount : hashEvents.length ≤ 8200512 := by
    rw [serial_observed_length _ _ _ _ h.result.trace, message_size]
    exact whole_call_code_bound _
  have value : encode (readLimbs out.mem (resultRegion c.cpu).base) = referenceBytes c.blob c.commitment := by
    change encode (readLimbs (runDecoded (restoreCode 96#64) start).mem (resultRegion c.cpu).base) = _
    rw [mem]
    exact run.result
  refine ⟨out, linked, ?_, status, value, pc, running, abi,
    fun p _ away => linked_frame linked c.authority p away running⟩
  simp only [List.length_append, h.prepareLength, wrapperCount, tailLen]
  change 32809 + hashEvents.length + 4 + child.length + 8 ≤ stepBound
  have := run.digestRun.bounded
  unfold stepBound
  omega

theorem serial_run {image : Image} {base : Word} (c : Invocation image base) :
    ∃ trace out, LinkedExecution (text image base) c.cpu trace out ∧ trace.length ≤ stepBound ∧ Result c out := by
  obtain ⟨_, _, _, _, hash⟩ := wrapper_runs_hash c
  obtain ⟨_, _, _, digest⟩ := wrapper_runs_digest hash
  obtain ⟨out, path, bound, result⟩ := finish_run digest
  exact ⟨_, out, path, bound, result⟩

end Crypto.Kzg.Challenge.ARM64
