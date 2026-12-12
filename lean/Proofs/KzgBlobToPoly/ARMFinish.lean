import Proofs.KzgBlobToPoly.ARMLoop
import Proofs.KzgFrPow.ARMReturn

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (restoreCode savedRegister frameMem read64_eq_of_cells writeWords_word)
open Crypto.Kzg.FrPow.ARM64 (Restoration restore_effect)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

theorem return_grants {base : Word} {c : Invocation base} {s : State}
    (point : ExitPoint c s) (progress : Progress c s (outputs c).length) : Restoration c.cpu s := by
  have reserved : 96 ≤ c.cpu.sp.toNat := by have := c.stackSpace; omega
  have mod16 : s.sp.toNat % 16 = 0 :=
    (congrArg (fun x : Word => x.toNat % 16) point.stack).trans
      (stackRegion_aligned c.cpu.sp 96 c.stackAligned (by decide) reserved)
  have aligned : s.spAligned = true := by
    simp only [State.spAligned, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    change (s.sp &&& 15#64).toNat = 0
    rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact mod16
  have savedAddress := point.stack.trans (saved_base c.cpu).symm
  refine ⟨point.stack, aligned, ?_, ?_⟩
  · intro i
    rw [savedAddress]
    exact caller_region_read _ _ (saved_valid c)
      (fun p held => progress.resources.stackReadable p (saved_inside c p held))
      (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    rw [savedAddress]
    have sameWord : s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
        (entered c.cpu).mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply progress.saved
      exact caller_region_contains_offset _ (saved_valid c) _ (by change 8 * i.val + j.val < 96; omega)
    rw [sameWord, (enter_fields c).memory, frameMem]
    change (Crypto.HMACSHA256.ARM64.writeWords _ (c.cpu.sp - 96#64) _ 12).read64 _ = _
    rw [← saved_base c.cpu]
    exact writeWords_word c.cpu.mem (savedArea c.cpu).base (fun j => c.cpu.readReg64 (savedRegister j))
      12 i.val i.isLt (by decide)

private theorem saved_lookup (i : Fin 13) (notX18 : i.val ≠ 0) :
    ∃ slot : Fin 12, savedRegister slot.val = .gpr (BitVec.ofNat 5 (18 + i.val)) := by
  let index : Nat := if i.val = 11 then 0 else if i.val = 12 then 1 else i.val + 1
  have bounded : index < 12 := by
    unfold index
    split
    · decide
    split
    · decide
    have := i.isLt
    omega
  refine ⟨⟨index, bounded⟩, ?_⟩
  have cap := i.isLt
  by_cases last : i.val = 12
  · simp [index, last, savedRegister, Arm64.Reg.lr]
  by_cases fp : i.val = 11
  · simp [index, fp, savedRegister, Arm64.Reg.x29]
  have positive : i.val + 1 ≠ 0 := by omega
  have above : i.val + 1 ≠ 1 := by omega
  have offset : 17 + (i.val + 1) = 18 + i.val := by omega
  simp only [index, fp, last, if_false, savedRegister, positive, above, offset]

private theorem wrapper_abi (s out : State) (platform : RegisterFrame platformRegisters s out)
    (stack : out.sp = s.sp)
    (saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) :
    ModeledCPUABI s out := by
  refine ⟨?_, stack, platform.vectors, platform.fpsr, platform.threadPointer⟩
  funext i
  unfold nonvolatile
  by_cases x18 : i.val = 0
  · simpa only [x18] using platform.regs 18#5 (by decide)
  · obtain ⟨slot, reg⟩ := saved_lookup i x18
    rw [← reg]
    exact saved slot

def returned (s : State) := runDecoded leave s

structure SerialResult {base : Word} (c : Invocation base) (out : State)
    (events : List InstructionObservation) : Prop where
  path : LinkedExecution (imageAt base) c.cpu events out
  bounded : events.length ≤ 276 * c.n + 21
  status : out.readReg64 .x0 = BlobToPoly.status (inputs c)
  output : Progress c out (outputs c).length
  returned : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem serial {base : Word} (c : Invocation base) : ∃ out events, SerialResult c out events := by
  obtain ⟨prelude, preludeLen, enteredPath⟩ := enter_path c
  obtain ⟨finished, middle, loopRun⟩ := loop c (initialized c) (progress_start c enteredPath) (Nat.zero_le _)
  have exitReady := return_grants loopRun.exit loopRun.output
  obtain ⟨pc, stack, memory, status, _, saved⟩ := restore_effect exitReady
  have live : (returned finished).status = .Running := status.trans loopRun.exit.live
  obtain ⟨tail, replay, epilogue⟩ := wrapper_fragment fragments_checked.2.2.2.2.2.2.2
    loopRun.exit.pc (loopRun.output.resources.loaded .wrapper) live
  have entryFrame : RegisterFrame platformRegisters c.cpu (entered c.cpu) :=
    (enter_effect c) ▸ decoded_register_frame _ enter _ (by decide +kernel)
  have exitFrame : RegisterFrame platformRegisters finished (returned finished) :=
    decoded_register_frame _ leave _ (by decide +kernel)
  have statusFrame : RegisterFrame (fun i => i == 0) finished (returned finished) :=
    decoded_register_frame _ leave _ (by decide +kernel)
  refine ⟨returned finished, prelude ++ middle ++ tail, (enteredPath.append loopRun.path).append epilogue,
    ?_, (statusFrame.regs 0#5 (by decide)).trans loopRun.status, loopRun.output.with_memory memory,
    pc, live, wrapper_abi _ _ ((entryFrame.trans loopRun.platform).trans exitFrame) stack saved⟩
  rw [List.length_append, List.length_append, preludeLen, replay.event_count]
  have bound := loopRun.budget
  have count : leave.length = 7 := by decide +kernel
  omega

end Crypto.Kzg.BlobToPoly.ARM64
