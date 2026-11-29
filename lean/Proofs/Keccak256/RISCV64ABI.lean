import Proofs.Keccak256.RISCV64Call
import Proofs.Keccak256.RISCV64Execution

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)

def savedRegisters : List Reg :=
  [1#5, 3#5, 4#5, 8#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5]

def bodyRoster (roundBody : List Op) : List Op :=
  entryCode ++ ZeroBuffer.state.code ++ blockGuard ++ tailSetup ++ ZeroBuffer.tail.code ++
    [tailCopySetup] ++ copyCycle ++ [copyGuard] ++ paddingCode ++ [absorbSetup] ++ absorbCycle ++
    preparePermutation ++ roundBody ++ finishRound ++ afterBlock

def instructionRoster (roundBody : List Op) : List Op := bodyRoster roundBody ++ returnCode

def callBody (code : List Op) (msg : ByteArray) : List Op :=
  initializationCode ++ fullBlocksCode code (msg.size / EthLib.Cryptography.Hash.Keccak.RATE_256) ++
    finalBlockCode code (msg.size % EthLib.Cryptography.Hash.Keccak.RATE_256)

theorem callCode_eq (code : List Op) (msg : ByteArray) :
    callCode code msg = callBody code msg ++ returnCode := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 26000000 in
theorem saved_register_check :
    (roundCode.map fun body => (instructionRoster body).all fun op =>
      savedRegisters.all fun reg => decide (op.destination ≠ some reg)).getD false = true := by
  decide +kernel

private theorem checkZero {p : Op → Bool} {buffer : ZeroBuffer} (check : buffer.code.all p = true) (n : Nat) :
    (zeroPrefix buffer n).all p = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeroPrefix, List.all_append, check, ih]

private theorem checkAbsorb {p : Op → Bool} (check : absorbCycle.all p = true) (n : Nat) :
    (absorbPrefix n).all p = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [absorbPrefix, List.all_append, check, ih]

private theorem checkCopy {p : Op → Bool} (check : copyCycle.all p = true) (n : Nat) :
    (copyPrefix n).all p = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copyPrefix, List.all_append, check, ih]

private theorem checkRounds {p : Op → Bool} {code : List Op} (check : (code ++ finishRound).all p = true)
    (n : Nat) : (permutationCode code n).all p = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [permutationCode, List.all_append, ih, Bool.and_true]
    simpa only [List.all_append] using check

private theorem checkBlocks {p : Op → Bool} {code : List Op} (check : (fullBlockCode code).all p = true)
    (n : Nat) : (fullBlocksCode code n).all p = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fullBlocksCode, List.all_append, check, ih]

theorem call_body_roster {p : Op → Bool} {code : List Op} (check : (bodyRoster code).all p = true)
    (message : ByteArray) : (callBody code message).all p = true := by
  have chunk {part : List Op} (present : ∀ op ∈ part, op ∈ bodyRoster code) : part.all p = true :=
    List.all_eq_true.mpr fun op member => List.all_eq_true.mp check _ (present op member)
  have one : entryCode.all p = true := chunk (fun op mem => by simpa [bodyRoster, mem])
  have state : ZeroBuffer.state.code.all p = true := chunk (fun op mem => by simpa [bodyRoster, mem])
  have branch : blockGuard.all p = true := chunk (fun op mem => by simpa [bodyRoster, mem])
  have setup : tailSetup.all p = true := chunk (fun op mem => by simpa [bodyRoster, mem])
  have scratch : ZeroBuffer.tail.code.all p = true := chunk (fun op mem => by simpa [bodyRoster, mem])
  have startCopy : [tailCopySetup].all p = true := chunk (fun op mem => by
    simp only [List.mem_singleton] at mem
    subst op
    simp [bodyRoster])
  have copied : copyCycle.all p = true := chunk (fun op mem => by simpa [bodyRoster, mem])
  have stopCopy : [copyGuard].all p = true := chunk (fun op mem => by
    simp only [List.mem_singleton] at mem
    subst op
    simp [bodyRoster])
  have padded : paddingCode.all p = true := chunk (fun op mem => by simpa [bodyRoster, mem])
  have startAbsorb : [absorbSetup].all p = true := chunk (fun op mem => by
    simp only [List.mem_singleton] at mem
    subst op
    simp [bodyRoster])
  have absorbed : absorbCycle.all p = true := chunk (fun op mem => by simpa [bodyRoster, mem])
  have initRound : preparePermutation.all p = true := chunk (fun op mem => by simpa [bodyRoster, mem])
  have stepRound : (code ++ finishRound).all p = true := chunk (fun op mem => by
    rcases List.mem_append.mp mem with h | h <;> simp [bodyRoster, h])
  have stopRound : afterBlock.all p = true := chunk (fun op mem => by simpa [bodyRoster, mem])
  have block : (blockCode code).all p = true := by
    simp only [blockCode, List.all_append, startAbsorb, checkAbsorb absorbed, initRound,
      checkRounds stepRound, stopRound, Bool.and_self]
  have full : (fullBlockCode code).all p = true := by
    simp only [fullBlockCode, List.all_append, branch, block, Bool.and_self]
  have padding : (tailCode (message.size % EthLib.Cryptography.Hash.Keccak.RATE_256)).all p = true := by
    simp only [tailCode, List.all_append, setup, checkZero scratch, startCopy, checkCopy copied,
      stopCopy, padded, Bool.and_self]
  simp only [callBody, initializationCode, finalBlockCode, List.all_append, one, checkZero state,
    checkBlocks full, branch, padding, block, Bool.and_self]

theorem call_roster {p : Op → Bool} {code : List Op} (check : (instructionRoster code).all p = true)
    (message : ByteArray) : (callCode code message).all p = true := by
  simp only [instructionRoster, List.all_append, Bool.and_eq_true] at check
  rw [callCode_eq, List.all_append, call_body_roster check.1 message, check.2]
  rfl

theorem decoded_call_abi {code : List Op} (known : roundCode = some code)
    (cpu : CPU) (message : ByteArray) (r : Reg) (saved : r ∈ savedRegisters) :
    (runRoundCode (callCode code message) cpu).reg r = cpu.reg r := by
  have check := saved_register_check
  rw [known] at check
  simp only [Option.map_some, Option.getD_some] at check
  have path := call_roster check message
  apply runRoundCode_register
  intro op member
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp path _ member) r saved)

theorem Execution.run_code {base : Addr} {cpu out : CPU} {code : List Op}
    {events : List Crypto.RISCV64.Access} (path : Execution base cpu code events out) :
    runRoundCode code cpu = out := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact ih

set_option maxRecDepth 32768 in
set_option maxHeartbeats 26000000 in
theorem no_body_return_check :
    (roundCode.map fun body => (bodyRoster body).all (fun op => !op.retiredReturn)).getD false = true := by
  decide +kernel

theorem call_return_instruction (code : List Op) (message : ByteArray) :
    (callCode code message).getLast?.map Op.retiredReturn = some true := by
  rw [callCode_eq, List.getLast?_append]
  rfl

theorem call_no_early_return {code : List Op} (identified : roundCode = some code) (message : ByteArray) :
    (callCode code message).dropLast.all (fun op => !op.retiredReturn) = true := by
  have passes := no_body_return_check
  rw [identified] at passes
  simp only [Option.map_some, Option.getD_some] at passes
  have tailCheck : returnCode.dropLast.all (fun op => !op.retiredReturn) = true := by decide +kernel
  rw [callCode_eq, List.dropLast_append_of_ne_nil (by decide : returnCode ≠ []),
    List.all_append, call_body_roster passes message, tailCheck]
  rfl

/-- Transport the decoded computation and ABI results to a permission-checked
path once the path certificate has been established. -/
theorem fetched_call_matches {base : Addr} {cpu out : CPU} {code : List Op} {events : List Crypto.RISCV64.Access}
    (identified : roundCode = some code) (message : Crypto.Reference.ByteList) (entry : CallEntry base cpu message)
    (execution : Execution base cpu (callCode code message.bytes) events out) :
    runToReturn base (callCode code message.bytes).length cpu = some (out, events) ∧
    out.reg 10#5 = 0#64 ∧ out.reg 2#5 = cpu.reg 2#5 ∧
    (∀ r ∈ savedRegisters, out.reg r = cpu.reg r) ∧
    Crypto.ARM64.Imported.memoryBytes32 out.mem (cpu.reg 11#5) =
      (EthLib.Cryptography.Hash.Keccak.keccak256 message.bytes).map UInt8.toBitVec ∧
    ∀ p, FrameOutside (frameBase cpu) p → 32 ≤ (p - cpu.reg 11#5).toNat → out.mem.cells p = cpu.mem.cells p := by
  have final := execution.firstReturn (call_return_instruction code message.bytes)
    (call_no_early_return identified message.bytes) (Nat.le_refl _)
  have result := decoded_call_matches identified cpu message entry
  dsimp only at result
  rw [execution.run_code] at result
  refine ⟨final, result.1, result.2.1, ?_, result.2.2.1, result.2.2.2.1⟩
  intro r saved
  rw [← execution.run_code]
  exact decoded_call_abi identified cpu message.bytes r saved

end Crypto.Keccak256.RISCV64
