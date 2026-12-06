import Proofs.AES128GHASH.ARM64.Setup
import Proofs.AES128GHASH.ARM64.Grants
import Proofs.AES128GHASH.ARM64.ReplayLoop
import Proofs.AES128GHASH.ARM64.TailReference
import Proofs.AES128GHASH.ARM64.ReturnCore
import Proofs.AES128GHASH.ARM64.ABICode

namespace AES128GHASH.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded InstructionObservation caller_outside_delta)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted localInstruction)

private theorem block_abi : blockCode.all abiSafe = true := by
  simp [blockCode, abiSafety_fragments.2.2.2.1, abiSafety_inner 128,
    abiSafety_fragments.2.2.2.2.2.1]

private theorem full_abi (n : Nat) : (fullLoopCode n).all abiSafe = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fullLoopCode, fullCycleCode, ih, abiSafety_fragments.2.1,
      abiSafety_fragments.2.2.1, abiSafety_fragments.2.2.2.1, abiSafety_inner 128,
      abiSafety_fragments.2.2.2.2.2.1]

private theorem tail_abi (n : Nat) : (tailCycleCode n).all abiSafe = true := by
  simp [tailCycleCode, abiSafety_fragments.2.1, abiSafety_fragments.2.2.1,
    abiSafety_tail, block_abi]

private theorem finish_local : finishCode.all localInstruction = true := by
  simp [finishCode, checkStraightLine_permitted outer_code_bound.2.1,
    checkStraightLine_permitted outer_code_bound.2.2.2.2.2]

private theorem finish_abi : finishCode.all abiSafe = true := by decide +kernel

private theorem full_length (n : Nat) : (fullLoopCode n).length = 1809 * n := by
  have one : fullCycleCode.length = 1809 := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih => simp only [fullLoopCode, List.length_append, ih, one]; omega

private theorem tail_length (n : Nat) : (tailCycleCode n).length = 1813 + 5 * n := by
  have copy (n : Nat) : (tailCopyCode n).length = 5 * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [tailCopyCode, List.length_append, ih, show copyTailByte.length = 5 from rfl]
      omega
  have len : ((emptyGate ++ fullGate).length + (clearTail.length + selectTail.length) + blockCode.length) =
      1813 := by decide +kernel
  simp only [tailCycleCode, prepareTailCode, List.length_append, copy] at len ⊢
  omega

def optionalTail (rem : Nat) : List Arm64.Instr := if rem = 0 then [] else tailCycleCode rem

def ghashPath (size : Nat) : List Arm64.Instr :=
  ((beginCode ++ fullLoopCode (size / 16)) ++ optionalTail (size % 16)) ++ finishCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3300000 in
theorem SerialInvocation.serial {base : BitVec 64} (call : SerialInvocation base) :
    ∃ obs out, Replay (image base) call.cpu (ghashPath (count call.cpu).toNat) obs out ∧
      (ghashPath (count call.cpu).toNat).all localInstruction = true ∧ obs.length ≤ budget (count call.cpu).toNat ∧ SerialResult call out := by
  let entered := runDecoded beginCode call.cpu
  obtain ⟨beginObs, beginRun, enteredPC, y, h, args, enteredSP, enteredMem, enteredPtr, enteredCount⟩ :=
    call.load_replay
  change Replay _ _ _ _ entered at beginRun
  obtain ⟨_, _, _, _, _, _, _, _, _, reduction⟩ := begin_effect call.cpu call.yGrants call.hGrants
  have constant : hasReduction entered := reduction
  let size := (count call.cpu).toNat
  let n := size / 16
  let rem := size % 16
  have balance : size = 16 * n + rem := by dsimp [n, rem]; omega
  have below : rem < 16 := Nat.mod_lt _ (by decide)
  have fits : 16 * n ≤ (count entered).toNat := by rw [enteredCount]; change 16 * n ≤ size; omega
  have read (i : Nat) (more : i < n) : readPair entered
      (entered.readReg64 .x2 + BitVec.ofNat 64 (16*i)) := by
    unfold readPair
    rw [enteredMem, enteredPtr]
    apply call.inputBlockGrants
    change 16 * (i + 1) ≤ size
    omega
  have enteredCode : (image base).CodeLoaded entered.mem := by rw [enteredMem]; exact call.code
  let afterFull := runFullBlocks entered n
  obtain ⟨fullObs, fullRun⟩ :=
    full_blocks_replay entered n enteredPC beginRun.done_running enteredCode fits constant read
  have full := full_blocks_progress entered n fits constant read
  have partialPC : afterFull.pc = base + 0x20#64 := full.pc.trans enteredPC
  have partialSP : afterFull.sp = (scratchRegion call.cpu).base := full.sp.trans enteredSP
  have partialMem : afterFull.mem = call.cpu.mem := full.mem.trans enteredMem
  have partialArgs : HeaderFrame call.cpu afterFull := args.trans full.args
  have partialCursor : afterFull.readReg64 .x2 = call.cpu.readReg64 .x2 + BitVec.ofNat 64 (16 * n) := by
    rw [full.cursor, enteredPtr]
  have partialLeft : (count afterFull).toNat = size - 16 * n := by rw [full.left, enteredCount]
  have remLeft : (count afterFull).toNat = rem := by omega
  have partialCode : (image base).CodeLoaded afterFull.mem := by rw [partialMem]; exact call.code
  let accumulated := fullBlocksValue call.cpu.mem (call.cpu.readReg64 .x2)
    (limbsAt call.cpu.mem (yRegion call.cpu).base).pack (limbsAt call.cpu.mem (hRegion call.cpu).base).pack n
  have prefixHash : (rolling afterFull).pack = accumulated := by
    rw [full.hash, enteredMem, enteredPtr, y, h]
  have ref : call.reference = if rem = 0 then accumulated else
      mul (accumulated ^^^ ethPaddedBlock call.message (16 * n)) (limbsAt call.cpu.mem (hRegion call.cpu).base).pack :=
    call.reference_for_split
  let tailCode := optionalTail rem
  obtain ⟨tailObs, completed, tailRun, tailLocal, tailABI, tailBound, completedPC,
      completedSP, completedArgs, completedZero, completedHash, completedFrame, completedWritable⟩ :
      ∃ tailObs completed,
        Replay (image base) afterFull tailCode tailObs completed ∧
        tailCode.all localInstruction = true ∧ tailCode.all abiSafe = true ∧
        tailCode.length ≤ (if rem = 0 then 0 else 1888) ∧
        completed.pc = base + 0x20#64 ∧ completed.sp = (scratchRegion call.cpu).base ∧
        HeaderFrame call.cpu completed ∧ count completed = 0#64 ∧
        (rolling completed).pack = call.reference ∧
        (∀ p, ¬(scratchRegion call.cpu).Contains p → completed.mem.cells p = call.cpu.mem.cells p) ∧
        (∀ p w, completed.mem.canWrite p w = call.cpu.mem.canWrite p w) := by
    by_cases empty : rem = 0
    · have countZero : count afterFull = 0#64 := BitVec.eq_of_toNat_eq (remLeft.trans empty)
      have tailSkip : tailCode = [] := by simp [tailCode, optionalTail, empty]
      rw [tailSkip]
      refine ⟨[], afterFull, .nil afterFull fullRun.done_running, rfl, rfl, by simp, partialPC,
        partialSP, partialArgs, countZero, ?_, ?_, ?_⟩
      · rw [prefixHash, ref, if_pos empty]
      · intro p _
        rw [partialMem]
      · intro p w
        rw [partialMem]
    · have access := call.tail_access afterFull n partialMem partialSP partialCursor partialLeft
          (by omega) (by omega)
      obtain ⟨properties, observed, replay⟩ :=
        tail_cycle_effect afterFull partialPC fullRun.done_running partialCode full.constant access
      have tailTaken : tailCode = tailCycleCode (count afterFull).toNat := by
        simp [tailCode, optionalTail, empty, remLeft]
      rw [tailTaken]
      refine ⟨observed, _, replay, tail_cycle_allowed _, tail_abi _, ?_, properties.header.trans partialPC,
        properties.stack.trans partialSP, partialArgs.trans properties.args, properties.countZero, ?_, ?_, ?_⟩
      · rw [tail_length, if_neg empty, remLeft]
        omega
      · rw [properties.hash, prefixHash, full.key, h, call.tail_ref afterFull n partialMem partialCursor partialLeft
          (by change 16 * n ≤ size; omega), ref, if_neg empty]
      · intro p outside
        rw [properties.memory p (by rw [partialSP]; exact caller_outside_delta _ call.stackExtent p outside),
          partialMem]
      · intro p w
        rw [properties.write, partialMem]
  have finalY : completed.readReg64 .x0 = call.cpu.readReg64 .x0 := completedArgs.y
  have writable : writePair completed (completed.readReg64 .x0) := by
    unfold writePair
    rw [completedWritable, completedWritable, finalY]
    exact call.yWritePair
  have completedCode := tailRun.keeps_code tailLocal partialCode
  obtain ⟨finalObs, finalRun, _, output, returned, restored, finalFrame⟩ :=
    finish_replay completed completedPC tailRun.done_running completedCode completedZero writable
  have serialRun := ((beginRun.append fullRun).append tailRun).append finalRun
  have beginLocal := checkStraightLine_permitted outer_code_bound.1
  change ∃ obs out, Replay _ _ (((beginCode ++ fullLoopCode n) ++ tailCode) ++ finishCode) obs out ∧ _
  refine ⟨_, _, serialRun, ?_, ?_, ⟨?_, returned.trans completedArgs.link,
    serialRun.done_running, ?_, ?_⟩⟩
  · change (((beginCode ++ fullLoopCode n) ++ tailCode) ++ finishCode).all localInstruction = true
    simp [beginLocal, full_loop_local, tailLocal, finish_local]
  · rw [serialRun.event_count]
    simp only [List.length_append, full_length, show beginCode.length = 8 from rfl,
      show finishCode.length = 6 from rfl]
    have chunks : (size + 15) / 16 = n + if rem = 0 then 0 else 1 := by
      by_cases empty : rem = 0
      · rw [if_pos empty]; omega
      · rw [if_neg empty]; omega
    change 8 + 1809 * n + tailCode.length + 6 ≤ budget size
    rw [budget, chunks]
    by_cases empty : rem = 0
    · rw [if_pos empty] at tailBound ⊢
      omega
    · rw [if_neg empty] at tailBound ⊢
      omega
  · change (limbsAt (finish completed).mem (call.cpu.readReg64 .x0)).pack = call.reference
    rw [← finalY, output, completedHash]
  · apply ghash_replay_abi serialRun
    · simp [abiSafety_fragments.1, full_abi, tailABI, finish_abi]
    · rw [restored, completedSP]
      exact BitVec.sub_add_cancel _ _
  · intro p outsideY outsideScratch
    refine (finalFrame p ?_).trans (completedFrame p outsideScratch)
    rw [finalY]
    exact caller_outside_delta _ call.stateExtent p outsideY

theorem Invocation.serial {base : BitVec 64} (call : Invocation base) :
    ∃ obs out, Replay (image base) call.cpu (ghashPath (count call.cpu).toNat) obs out ∧
      (ghashPath (count call.cpu).toNat).all localInstruction = true ∧ obs.length ≤ budget (count call.cpu).toNat ∧ Result call out := by
  obtain ⟨obs, out, run, allowed, bounded, result⟩ := call.toSerialInvocation.serial
  exact ⟨obs, out, run, allowed, bounded, result.output, result.returns, result.running, result.abi,
    fun p _ outsideY outsideStack => result.frame p outsideY outsideStack⟩

#print axioms Invocation.serial
#print axioms SerialInvocation.serial
end AES128GHASH.ARM64
