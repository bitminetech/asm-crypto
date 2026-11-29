import Proofs.Keccak256.ARM64Call
import Proofs.ARM64.ImportedReturnFetch

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported
open EthLib.Cryptography.Hash.Keccak (RATE_256)

def isReturn : Arm64.Instr → Bool
  | .ret _ => true
  | _ => false

private theorem eval_scalar (base : Address) (i : Arm64.Instr) (cpu : Arm64.State)
    (permitted : permittedInstruction i = true) :
    (program base).evalInst i cpu = Arm64.execInstWithSvc Arm64.noSyscalls i cpu := by
  cases i <;> simp only [permittedInstruction, Bool.false_eq_true] at permitted <;> rfl

theorem Execution.running_after {base : Address} {cpu out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (execution : Execution base cpu code events out) :
    cpu.status = .Running := by
  cases execution <;> assumption

theorem Execution.first_return {base : Address} {before : List Arm64.Instr} {target : Arm64.Reg}
    {cpu out : Arm64.State} {events : List InstructionObservation}
    (execution : Execution base cpu (before ++ [Arm64.Instr.ret target]) events out)
    (ordinary : (before ++ [Arm64.Instr.ret target]).all permittedInstruction = true)
    (onlyLast : before.all (fun i => !isReturn i) = true) :
    runToReturn (program base) (before.length + 1) cpu = some out := by
  induction before generalizing cpu events with
  | nil =>
    cases execution with
    | step current fetched later =>
      cases later with
      | nil _ after =>
        have evaluated := eval_scalar base (.ret target) cpu rfl
        change runToReturn (program base) (0 + 1) cpu = _
        rw [runToReturn_return (program base) 0 cpu target current fetched (evaluated ▸ after), evaluated]
  | cons i tail ih =>
    cases execution with
    | step current fetched later =>
      have membership : (i :: (tail ++ [Arm64.Instr.ret target])).all permittedInstruction = true := ordinary
      simp only [List.all_cons, Bool.and_eq_true] at membership onlyLast
      have step := eval_scalar base i cpu membership.1
      have notReturn (r : Arm64.Reg) : i ≠ .ret r := by
        intro equation
        simp [equation, isReturn] at onlyLast
      exact (runToReturn_nonret (program base) (tail.length + 1) cpu i current fetched
        (step ▸ later.running_after) notReturn).trans (by
          rw [step]
          exact ih later membership.2 onlyLast.2)

def bodyCode (code : List Arm64.Instr) (message : ByteArray) : List Arm64.Instr :=
  initializeCode ++ fullBlocksCode code (message.size / RATE_256) ++
    finalBlockCode code (message.size % RATE_256) ++ returnCode.dropLast

theorem call_last (code : List Arm64.Instr) (message : ByteArray) :
    callCode code message = bodyCode code message ++ [.ret .lr] := by
  have ends : returnCode = returnCode.dropLast ++ [.ret .lr] := by decide +kernel
  unfold callCode bodyCode
  simp only [List.append_assoc]
  exact congrArg (fun tail => initializeCode ++ (fullBlocksCode code (message.size / RATE_256) ++
    (finalBlockCode code (message.size % RATE_256) ++ tail))) ends

private theorem body_roster {p : Arm64.Instr → Bool} {code : List Arm64.Instr}
    (init : initializeCode.all p = true) (guard : blockGuard.all p = true)
    (absorbStart : [absorbSetup].all p = true) (absorbCycleGood : absorbCycle.all p = true)
    (prepare : preparePermutation.all p = true) (round : code.all p = true)
    (latch : finishRound.all p = true) (after : [afterBlock].all p = true)
    (tailInit : zeroTailCode.all p = true) (tailReady : tailSetup.all p = true)
    (copyGood : copyCycle.all p = true) (branchGood : copyGuard.all p = true)
    (suffixGood : suffixCode.all p = true) (returnGood : returnCode.dropLast.all p = true)
    (message : ByteArray) : (bodyCode code message).all p = true := by
  have absorbed (n : Nat) : (absorbPrefix n).all p = true := by
    induction n with
    | zero => rfl
    | succ n ih => simp [absorbPrefix, List.all_append, ih, absorbCycleGood]
  have permuted (n : Nat) : (permutationCode code n).all p = true := by
    induction n with
    | zero => rfl
    | succ n ih => simp [permutationCode, List.all_append, ih, round, latch]
  have block : (blockCode code).all p = true := by
    simp only [blockCode, List.all_append, absorbStart, absorbed, prepare, permuted, after, Bool.and_self]
  have loops (n : Nat) : (fullBlocksCode code n).all p = true := by
    induction n with
    | zero => rfl
    | succ n ih => simp [fullBlocksCode, fullBlockCode, List.all_append, ih, guard, block]
  have copied (n : Nat) : (copyPrefix n).all p = true := by
    induction n with
    | zero => rfl
    | succ n ih => simp [copyPrefix, List.all_append, ih, copyGood]
  simp only [bodyCode, finalBlockCode, tailCode, List.all_append, init, loops, guard, tailInit, tailReady,
    copied, branchGood, suffixGood, block, returnGood, Bool.and_self]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem body_has_no_return {code : List Arm64.Instr} (identified : roundCode = some code) (message : ByteArray) :
    (bodyCode code message).all (fun i => !isReturn i) = true := by
  have roundCheck : (roundCode.map (fun ops => ops.all fun i => !isReturn i)).getD false = true := by decide +kernel
  rw [identified] at roundCheck
  exact body_roster (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) roundCheck (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) message

set_option maxRecDepth 8192 in
theorem native_call_returns {base : Address} {code : List Arm64.Instr} (identified : roundCode = some code)
    (cpu : Arm64.State) (message : Crypto.Reference.ByteList) (entry : CallEntry base cpu message)
    (load : (program base).CodeLoaded cpu.mem)
    (digestOutside : ∀ i : Fin 32, OutsideFrameWords (frameBase cpu)
      (cpu.readReg64 .x1 + BitVec.ofNat 64 i.val)) :
    let out := runRoundCode (callCode code message.bytes) cpu
    ∃ events,
      Execution base cpu (callCode code message.bytes) events out ∧
      runToReturn (program base) (callCode code message.bytes).length cpu = some out ∧
      out.readReg64 .x0 = 0#64 ∧ out.sp = cpu.sp ∧ out.pc = cpu.readReg64 .lr ∧ out.status = .Running ∧
      memoryBytes32 out.mem (cpu.readReg64 .x1) =
        (EthLib.Cryptography.Hash.Keccak.keccak256 message.bytes).map UInt8.toBitVec ∧
      ∀ p, OutsideFrameWords (frameBase cpu) p → 32 ≤ (p - cpu.readReg64 .x1).toNat →
        out.mem.cells p = cpu.mem.cells p := by
  obtain ⟨success, stack, link, running, digest, frame, path⟩ := decoded_call_matches identified cpu message entry digestOutside
  have instructions := path.permitted
  obtain ⟨events, execution⟩ := path.execute load instructions running
  refine ⟨events, execution, ?_, success, stack, link, running, digest, frame⟩
  have route := call_last code message.bytes
  obtain ⟨exec, allowed⟩ := And.intro execution instructions
  rw [route] at exec allowed
  have result := exec.first_return allowed (body_has_no_return identified message.bytes)
  simpa only [route, List.length_append, List.length_singleton] using result

end Crypto.Keccak256.ARM64
