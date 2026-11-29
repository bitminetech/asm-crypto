import Proofs.Keccak256.RISCV64DataGrants
import Proofs.Keccak256.RISCV64Call

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr Access CPU Instruction)
open EthLib.Cryptography.Hash.Keccak

def ReadWords (initial : CPU) (frame : Addr) (n : Nat) : Prop :=
  ∀ i < n, allowed initial (.read (wordAddress frame i) .double) = true

def WriteWords (initial : CPU) (frame : Addr) (n : Nat) : Prop :=
  ∀ i < n, allowed initial (.write (wordAddress frame i) .double) = true

private theorem allocation_data (cpu : CPU) :
    dataTrace entryAllocation cpu = [.write (wordAddress (frameBase cpu) 53) .double] := by
  simp (config := { decide := true }) [dataTrace, Op.dataOperands, entryAllocation, Op.step,
    HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses, wordAddress, frameBase]

private theorem header_data (cpu : CPU) :
    dataTrace entryRead cpu =
      [.read (cpu.reg 10#5 + 8#64) .double, .read (cpu.reg 10#5 + 16#64) .double] := by
  simp (config := { decide := true }) [dataTrace, Op.dataOperands, entryRead, Op.step,
    HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses]

private theorem saves_data (cpu : CPU) :
    dataTrace entrySave cpu =
      [.write (wordAddress (cpu.reg 2#5) 50) .double, .write (wordAddress (cpu.reg 2#5) 51) .double,
       .write (wordAddress (cpu.reg 2#5) 52) .double] := by
  simp [dataTrace, Op.dataOperands, entrySave, Op.step, HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Op.accesses, wordAddress]

private theorem allocated_pointers (cpu : CPU) :
    (runRoundCode entryAllocation cpu).reg 2#5 = frameBase cpu ∧
    (runRoundCode entryAllocation cpu).reg 10#5 = cpu.reg 10#5 := by
  rw [allocation_effect]
  simp (config := { decide := true })

private theorem header_stack (cpu : CPU) : (runRoundCode entryRead cpu).reg 2#5 = cpu.reg 2#5 := by
  rw [read_entry_effect]
  simp (config := { decide := true })

set_option maxRecDepth 16384 in
theorem entry_data (cpu : CPU) :
    dataTrace entryCode cpu =
      [.write (wordAddress (frameBase cpu) 53) .double,
       .read (cpu.reg 10#5 + 8#64) .double,
       .read (cpu.reg 10#5 + 16#64) .double,
       .write (wordAddress (frameBase cpu) 50) .double,
       .write (wordAddress (frameBase cpu) 51) .double,
       .write (wordAddress (frameBase cpu) 52) .double] := by
  rw [entryCode, dataTrace_append, dataTrace_append, allocation_data, header_data, saves_data,
    runRoundCode_append, header_stack, (allocated_pointers cpu).1, (allocated_pointers cpu).2]
  rfl

set_option maxRecDepth 8192 in
theorem zero_cycle_data (buffer : ZeroBuffer) (cpu : CPU) (n : Nat)
    (index : cpu.reg 5#5 = BitVec.ofNat 64 (8 * n)) :
    dataTrace buffer.code cpu = [.write (wordAddress (buffer.address cpu) n) .double] := by
  cases buffer <;>
    simp (config := { decide := true }) [dataTrace, Op.dataOperands, ZeroBuffer.code, ZeroBuffer.address,
      Op.step, HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses, index, wordAddress]

theorem zeros_granted (buffer : ZeroBuffer) (base : Addr) (cpu initial : CPU)
    (entry : ZeroReady buffer base cpu 0) (grants : WriteWords initial (buffer.address cpu) buffer.words)
    (n : Nat) (within : n ≤ buffer.words) :
    (dataTrace (zeroPrefix buffer n) cpu).all (allowed initial) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := runRoundCode (zeroPrefix buffer n) cpu
    obtain ⟨cursor, pointer, _, _⟩ := zero_prefix buffer base cpu entry n (by omega)
    have operands : dataTrace buffer.code mid = [.write (wordAddress (buffer.address cpu) n) .double] := by
      rw [zero_cycle_data buffer mid n cursor.indexAt, pointer]
    rw [zeroPrefix, dataTrace_append, List.all_append, ih (by omega), operands]
    simp only [List.all_cons, List.all_nil, grants n (by omega), Bool.and_self]

theorem initialization_granted {base : Addr} {cpu initial : CPU} (message : Crypto.Reference.ByteList)
    (entry : CallEntry base cpu message) (writes : WriteWords initial (frameBase cpu) 54)
    (offset : allowed initial (.read (cpu.reg 10#5 + 8#64) .double) = true)
    (count : allowed initial (.read (cpu.reg 10#5 + 16#64) .double) = true) :
    (dataTrace initializationCode cpu).all (allowed initial) = true := by
  let mid := runRoundCode entryCode cpu
  obtain ⟨pc, stack, cursor, _⟩ := entry_effect base cpu entry.pc (entry_metadata_disjoint cpu message entry)
  have writesZero : WriteWords initial (ZeroBuffer.state.address mid) ZeroBuffer.state.words := by
    change mid.reg 2#5 = frameBase cpu at stack
    intro i hi
    change allowed initial (.write (wordAddress (mid.reg 2#5) i) .double) = true
    rw [stack]
    exact writes i (by change i < 25 at hi; omega)
  have zero := zeros_granted .state base mid initial ⟨pc, cursor, trivial⟩ writesZero 25 (by decide)
  rw [initializationCode, dataTrace_append, List.all_append, entry_data, zero]
  simp only [List.all_cons, List.all_nil, writes 53 (by decide), offset, count, writes 50 (by decide),
    writes 51 (by decide), writes 52 (by decide), Bool.and_self]

set_option maxRecDepth 8192 in
theorem guard_data (cpu : CPU) :
    dataTrace blockGuard cpu =
      [.read (wordAddress (cpu.reg 2#5) 51) .double, .read (wordAddress (cpu.reg 2#5) 50) .double] := by
  simp (config := { decide := true }) [dataTrace, Op.dataOperands, blockGuard,
    Op.step, HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses, wordAddress]

set_option maxRecDepth 8192 in
theorem absorb_cycle_data (cpu : CPU) (index : Nat) (offset : cpu.reg 5#5 = BitVec.ofNat 64 (8 * index)) :
    dataTrace absorbCycle cpu =
      [.read (wordAddress (cpu.reg 7#5) index) .double,
       .read (wordAddress (cpu.reg 2#5) index) .double,
       .write (wordAddress (cpu.reg 2#5) index) .double] := by
  simp (config := { decide := true }) [dataTrace, Op.dataOperands, absorbCycle,
    Op.step, HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses, wordAddress, offset]

set_option maxRecDepth 8192 in
theorem absorb_granted (base : Addr) (cpu initial : CPU) (pc : cpu.pc = base + 0x8c#64)
    (index : cpu.reg 5#5 = 0#64) (rate : cpu.reg 28#5 = 136#64)
    (separated : ∀ i < 17, ∀ j : Fin 8,
      136 ≤ (wordAddress (cpu.reg 7#5) i + BitVec.ofNat 64 j.val - cpu.reg 2#5).toNat)
    (input : ReadWords initial (cpu.reg 7#5) 17) (read : ReadWords initial (cpu.reg 2#5) 17)
    (write : WriteWords initial (cpu.reg 2#5) 17) (n : Nat) (within : n ≤ 17) :
    (dataTrace (absorbPrefix n) cpu).all (allowed initial) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := runRoundCode (absorbPrefix n) cpu
    have state : AbsorbState base cpu mid n := absorb_prefix base cpu pc index rate separated n (by omega)
    have operands := absorb_cycle_data mid n state.index
    rw [state.source, state.stack] at operands
    rw [absorbPrefix, dataTrace_append, List.all_append, ih (by omega), operands]
    simp only [List.all_cons, List.all_nil, input n (by omega), read n (by omega), write n (by omega), Bool.and_self]

set_option maxRecDepth 8192 in
theorem prep_data (cpu : CPU) :
    dataTrace preparePermutation cpu =
      [.write (wordAddress (cpu.reg 2#5) 50) .double,
       .read (wordAddress (cpu.reg 2#5) 51) .double,
       .write (wordAddress (cpu.reg 2#5) 51) .double] := by
  simp (config := { decide := true }) [dataTrace, Op.dataOperands, preparePermutation,
    Op.step, HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses, wordAddress]

private theorem round_data {op : Op} {command : Assignment} {cpu initial : CPU} {frame table : Addr} {rc : UInt64}
    (identified : roundInstruction op = some command) (entry : RoundTable cpu frame table rc)
    (reads : ReadWords initial frame 50) (writes : WriteWords initial frame 50)
    (constant : allowed initial (.read table .double) = true) :
    (op.dataOperands cpu).all (allowed initial) = true := by
  cases op with
  | xorImmediate => rfl
  | core inst =>
    cases inst with
    | sub | lui | jal => simp [roundInstruction] at identified
    | scalar i =>
      rcases i with ⟨operation, width⟩
      cases operation with
      | load w dst r off =>
        cases w <;> try (simp [roundInstruction] at identified)
        by_cases onStack : r = 2#5
        · subst r
          cases accepted : stackWord off with
          | none => simp [roundInstruction, stack, accepted] at identified
          | some slot =>
            obtain ⟨fit, atSlot⟩ := stackWord_offset accepted
            simpa [Op.dataOperands, Crypto.RISCV64.Op.accesses, entry.stack, ← atSlot, wordAddress] using reads slot fit
        · by_cases onTable : r = 17#5 ∧ off = 0#64
          · rcases onTable with ⟨rfl, rfl⟩
            simpa [Op.dataOperands, Crypto.RISCV64.Op.accesses, entry.pointerAt] using constant
          · simp [roundInstruction, onStack, onTable] at identified
      | store w src r off =>
        cases w <;> try (simp [roundInstruction] at identified)
        by_cases onStack : r = 2#5
        · subst r
          cases accepted : stackWord off with
          | none => simp [roundInstruction, stack, accepted] at identified
          | some slot =>
            obtain ⟨fit, atSlot⟩ := stackWord_offset accepted
            simpa [Op.dataOperands, Crypto.RISCV64.Op.accesses, entry.stack, ← atSlot, wordAddress] using writes slot fit
        · simp [roundInstruction, onStack] at identified
      | _ => rfl

set_option maxRecDepth 8192 in
theorem round_code_data {code : List Op} {commands : List Assignment}
    (decoded : code.mapM roundInstruction = some commands) (pointers : commands.all keepsRoundPointers = true)
    {cpu initial : CPU} {frame table : Addr} {rc : UInt64} (entry : RoundTable cpu frame table rc)
    (reads : ReadWords initial frame 50) (writes : WriteWords initial frame 50)
    (constant : allowed initial (.read table .double) = true) :
    (dataTrace code cpu).all (allowed initial) = true := by
  induction code generalizing commands cpu with
  | nil => rfl
  | cons op tail ih =>
    cases head : roundInstruction op with
    | none => simp [List.mapM_cons, head] at decoded
    | some command =>
      cases more : tail.mapM roundInstruction with
      | none => simp [List.mapM_cons, head, more] at decoded
      | some rest =>
        have both : command :: rest = commands := by simpa [List.mapM_cons, head, more, pure] using decoded
        subst commands
        simp only [List.all_cons, Bool.and_eq_true] at pointers
        simp only [dataTrace, List.all_append, Bool.and_eq_true]
        exact ⟨round_data head entry reads writes constant,
          ih more pointers.2 (entry.after_instruction head pointers.1)⟩

theorem native_round_data {code : List Op} (identified : roundCode = some code)
    {cpu initial : CPU} {frame table : Addr} (i : Fin ROUNDS) (entry : RoundTable cpu frame table RC[i])
    (reads : ReadWords initial frame 50) (writes : WriteWords initial frame 50)
    (constant : allowed initial (.read table .double) = true) :
    (dataTrace code cpu).all (allowed initial) = true := by
  obtain ⟨commands, converted, _⟩ := round_computes (readWord frame cpu) i
  have pointers := checkedRoundPointers
  rw [converted] at pointers
  have code := show List.mapM roundInstruction code = some commands by
    simpa [roundProgram, identified] using converted
  exact round_code_data code pointers entry reads writes constant

private theorem round_latch_data (cpu : CPU) : dataTrace finishRound cpu = [] := rfl

theorem permutation_granted {base frame table : Addr} {code : List Op} (identified : roundCode = some code)
    (initial cpu : CPU) (remaining index : Nat) (count : index + remaining ≤ ROUNDS)
    (entry : PermutationEntry base frame table cpu index remaining)
    (reads : ReadWords initial frame 50) (writes : WriteWords initial frame 50)
    (constant : ReadWords initial table ROUNDS) :
    (dataTrace (permutationCode code remaining) cpu).all (allowed initial) = true := by
  induction remaining generalizing index cpu with
  | zero => rfl
  | succ remaining ih =>
    have inside : index < ROUNDS := by omega
    let i : Fin ROUNDS := ⟨index, inside⟩
    have round : RoundTable cpu frame (wordAddress table index) RC[i] :=
      ⟨entry.stack, entry.constants, entry.tableWords i, entry.tableDisjoint i⟩
    have g := native_round_data identified i round reads writes (constant index inside)
    obtain ⟨_, next, _, _⟩ := permutation_step identified remaining index cpu count entry
    rw [permutationCode, dataTrace_append, dataTrace_append, round_latch_data, List.append_nil,
      List.all_append, g, ih (runRoundCode (code ++ finishRound) cpu) (index + 1) (by omega) next]
    rfl

theorem after_block_data (cpu : CPU) :
    dataTrace afterBlock cpu = [.read (wordAddress (cpu.reg 2#5) 52) .double] := by rfl

set_option maxRecDepth 8192 in
theorem block_granted {base : Addr} {code : List Op} (identified : roundCode = some code)
    (initial cpu : CPU) (block : Nat → UInt64) (left : Nat) (last : Bool)
    (entry : BlockEntry base cpu block left last) (input : ReadWords initial (cpu.reg 7#5) 17)
    (reads : ReadWords initial (cpu.reg 2#5) 54) (writes : WriteWords initial (cpu.reg 2#5) 54)
    (constant : ReadWords initial (base + 0x560#64) ROUNDS) :
    (dataTrace (blockCode code) cpu).all (allowed initial) = true := by
  obtain ⟨_, _, stage⟩ := run_block identified cpu block left last entry
  let ready := absorbSetup.step cpu
  have safe : ∀ i < 17, ∀ k : Fin 8,
      136 ≤ (wordAddress (ready.reg 7#5) i + BitVec.ofNat 64 k.val - ready.reg 2#5).toNat := by
    rw [stage.absorbStack, stage.absorbSource]
    exact entry.separated
  have absorbed := absorb_granted base ready initial stage.absorbPC stage.absorbIndex stage.absorbRate safe
    (by rw [stage.absorbSource]; exact input)
    (by rw [stage.absorbStack]; exact fun i hi => reads i (by omega))
    (by rw [stage.absorbStack]; exact fun i hi => writes i (by omega)) 17 (by decide)
  have prep : (dataTrace preparePermutation (afterAbsorb cpu)).all (allowed initial) = true := by
    rw [prep_data, stage.absorbedStack]
    simp only [List.all_cons, List.all_nil, writes 50 (by decide), reads 51 (by decide),
      writes 51 (by decide), Bool.and_self]
  have permutations := permutation_granted identified initial (permutationStart cpu) 24 0 (by decide)
    stage.ready (fun i fit => reads i (by omega)) (fun i fit => writes i (by omega)) constant
  obtain ⟨_, final, _, _⟩ := run_permutation identified 24 0 (permutationStart cpu) (by decide) stage.ready
  have latch : (dataTrace afterBlock (runRoundCode (permutationCode code 24) (permutationStart cpu))).all
      (allowed initial) = true := by
    rw [after_block_data, final.stack]
    simp only [List.all_cons, List.all_nil, reads 52 (by decide), Bool.and_self]
  have absorbHead : dataTrace [absorbSetup] cpu = [] := rfl
  have runHead : runRoundCode [absorbSetup] cpu = absorbSetup.step cpu := rfl
  change (dataTrace (absorbPrefix 17) (absorbSetup.step cpu)).all (allowed initial) = true at absorbed
  simp only [permutationStart, afterAbsorb] at prep permutations latch
  simp only [blockCode, dataTrace_append, runRoundCode_append, absorbHead, runHead, List.nil_append,
    List.all_append, absorbed, prep, permutations, latch, Bool.and_self]

theorem guard_granted (initial cpu : CPU) (reads : ReadWords initial (cpu.reg 2#5) 54) :
    (dataTrace blockGuard cpu).all (allowed initial) = true := by
  rw [guard_data]
  simp only [List.all_cons, List.all_nil, reads 51 (by decide), reads 50 (by decide), Bool.and_self]

theorem full_blocks_granted {base frame input digest : Addr} {code : List Op} (identified : roundCode = some code)
    (initial cpu : CPU) (message : ByteArray) (fits : message.size < 2^64)
    (entry : FullBlockEntry base frame input digest message cpu 0)
    (payload : ReadWords initial input (message.size / 8)) (reads : ReadWords initial frame 54)
    (writes : WriteWords initial frame 54) (constant : ReadWords initial (base + 0x560#64) ROUNDS)
    (n : Nat) (within : n ≤ message.size / RATE_256) :
    (dataTrace (fullBlocksCode code n) cpu).all (allowed initial) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have entire : RATE_256 * (n + 1) ≤ message.size := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < RATE_256)).mp within
    let current := runRoundCode (fullBlocksCode code n) cpu
    obtain ⟨ready, _, _⟩ := run_full_blocks identified cpu message fits entry n (by omega)
    obtain ⟨_, _, _, start⟩ := run_full_block identified current message fits n entire ready
    have guard : (dataTrace blockGuard current).all (allowed initial) = true :=
      guard_granted initial current (ready.stack.symm ▸ reads)
    have blockRead : ReadWords initial (input + BitVec.ofNat 64 (RATE_256 * n)) 17 := by
      intro i bound
      have atWord : wordAddress (input + BitVec.ofNat 64 (RATE_256 * n)) i = wordAddress input (17 * n + i) := by
        rw [wordAddress, wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
        have offset : RATE_256 * n + 8 * i = 8 * (17 * n) + 8 * i := by
          change 136 * n + 8 * i = 8 * (17 * n) + 8 * i
          omega
        exact congrArg (fun a => input + BitVec.ofNat 64 a) offset
      rw [atWord]
      apply payload
      change 136 * (n + 1) ≤ message.size at entire
      omega
    have block := block_granted identified initial (runRoundCode blockGuard current)
      (fun lane => Internal.laneAt message (RATE_256 * n + 8 * lane))
      (message.size - RATE_256 * n) false start.entry
      (start.source.symm ▸ blockRead) (start.stack.symm ▸ reads) (start.stack.symm ▸ writes) constant
    rw [fullBlocksCode, dataTrace_append, List.all_append, ih (by omega), fullBlockCode, dataTrace_append,
      List.all_append, guard, block]
    rfl

theorem copy_cycle_data (cpu : CPU) {n : Nat} (index : cpu.reg 5#5 = BitVec.ofNat 64 n) :
    dataTrace copyCycle cpu =
      [.read (cpu.reg 7#5 + BitVec.ofNat 64 n) .byte, .write (cpu.reg 29#5 + BitVec.ofNat 64 n) .byte] := by
  simp (config := { decide := true }) [copyCycle, copyGuard, copyBody, dataTrace, Op.dataOperands, Op.step,
    HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses, index]
  cases taken : Crypto.RISCV64.Branch.taken .geu (BitVec.ofNat 64 n) (cpu.reg 6#5) <;>
    simp [taken, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.advance] at index ⊢
  all_goals exact index

theorem copy_granted (base : Addr) (cpu initial : CPU) (remaining : Nat) (short : remaining < 136)
    (pc : cpu.pc = base + 0x4a#64) (index : cpu.reg 5#5 = 0#64)
    (limit : cpu.reg 6#5 = BitVec.ofNat 64 remaining)
    (apart : ∀ i < remaining, 136 ≤
      (cpu.reg 7#5 + BitVec.ofNat 64 i - cpu.reg 29#5).toNat)
    (read : ∀ i < remaining, allowed initial (.read (cpu.reg 7#5 + BitVec.ofNat 64 i) .byte) = true)
    (write : ∀ i < remaining, allowed initial (.write (cpu.reg 29#5 + BitVec.ofNat 64 i) .byte) = true)
    (n : Nat) (within : n ≤ remaining) :
    (dataTrace (copyPrefix n) cpu).all (allowed initial) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := runRoundCode (copyPrefix n) cpu
    have cursor : CopyState base cpu mid n remaining :=
      copy_prefix base cpu remaining short pc index limit apart n (by omega)
    have ops := copy_cycle_data mid cursor.index
    rw [cursor.source, cursor.buffer] at ops
    rw [copyPrefix, dataTrace_append, List.all_append, ih (by omega), ops]
    simp only [List.all_cons, List.all_nil, read n (by omega), write n (by omega), Bool.and_self]

def ReadBytes (initial : CPU) (base : Addr) (length : Nat) : Prop :=
  ∀ i < length, allowed initial (.read (base + BitVec.ofNat 64 i) .byte) = true

def WriteBytes (initial : CPU) (base : Addr) (length : Nat) : Prop :=
  ∀ i < length, allowed initial (.write (base + BitVec.ofNat 64 i) .byte) = true

set_option maxRecDepth 16384 in
theorem padding_data (cpu : CPU) (n : Nat) (size : cpu.reg 6#5 = BitVec.ofNat 64 n) :
    dataTrace paddingCode cpu =
      [.read (cpu.reg 29#5 + BitVec.ofNat 64 n) .byte,
       .write (cpu.reg 29#5 + BitVec.ofNat 64 n) .byte,
       .read (cpu.reg 29#5 + 135#64) .byte,
       .write (cpu.reg 29#5 + 135#64) .byte,
       .write (wordAddress (cpu.reg 2#5) 51) .double,
       .write (wordAddress (cpu.reg 2#5) 52) .double] := by
  simp (config := { decide := true }) [dataTrace, Op.dataOperands, paddingCode, Op.step,
    HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses, wordAddress, size]

set_option maxRecDepth 8192 in
theorem tail_granted {base : Addr} (initial cpu : CPU) (message : ByteArray)
    (entry : TailEntry base cpu message)
    (input : ReadBytes initial (cpu.reg 7#5) (message.size % RATE_256))
    (scratchReads : ReadBytes initial (scratchAddress cpu) 136)
    (scratchWrites : WriteBytes initial (scratchAddress cpu) 136)
    (scratchZero : WriteWords initial (scratchAddress cpu) 17)
    (frame : WriteWords initial (cpu.reg 2#5) 54) :
    (dataTrace (tailCode (message.size % RATE_256)) cpu).all (allowed initial) = true := by
  let remaining := message.size % RATE_256
  have short : remaining < 136 := Nat.mod_lt _ (by decide)
  obtain ⟨_, _, stages⟩ := prepare_tail cpu message entry
  have clear := zeros_granted .tail base (tailInitial cpu) initial stages.zeroReady
    (by change WriteWords initial ((tailInitial cpu).reg 29#5) 17; rw [stages.zeroBuffer]; exact scratchZero)
    17 (by decide)
  have disjoint : ∀ i < remaining, 136 ≤ ((tailCopyStart cpu).reg 7#5 + BitVec.ofNat 64 i -
      (tailCopyStart cpu).reg 29#5).toNat := by
    rw [stages.copyFrom, stages.copyBuffer]
    exact entry.apart
  have copying := copy_granted base (tailCopyStart cpu) initial remaining short stages.copyPC stages.copyIndex
    stages.copySize disjoint (by rw [stages.copyFrom]; exact input)
    (by rw [stages.copyBuffer]; exact fun i h => scratchWrites i (by omega)) remaining (Nat.le_refl _)
  have padding : (dataTrace paddingCode (tailFilled cpu remaining)).all (allowed initial) = true := by
    rw [padding_data _ remaining stages.copiedSize, stages.copiedBuffer, stages.copiedFrame]
    have readLast := scratchReads 135 (by decide)
    have writeLast := scratchWrites 135 (by decide)
    simp only [List.all_cons, List.all_nil, scratchReads remaining short, scratchWrites remaining short,
      readLast, writeLast, frame 51 (by decide), frame 52 (by decide), Bool.and_self]
  have setup : dataTrace tailSetup cpu = [] := rfl
  have start (s : CPU) : dataTrace [tailCopySetup] s = [] := rfl
  have guard (s : CPU) : dataTrace [copyGuard] s = [] := rfl
  have stageRun (s : CPU) : runRoundCode [tailCopySetup] s = tailCopySetup.step s := rfl
  have filled : runRoundCode [copyGuard] (runRoundCode (copyPrefix remaining) (tailCopyStart cpu)) =
      tailFilled cpu remaining := (runRoundCode_append _ _ _).symm
  dsimp only [remaining] at copying padding filled
  simp only [tailCode, dataTrace_append, runRoundCode_append, stageRun, setup, start, guard, List.nil_append,
    List.append_nil, List.all_append, ← show tailInitial cpu = runRoundCode tailSetup cpu from rfl,
    ← show tailCopyStart cpu = tailCopySetup.step (runRoundCode (zeroPrefix .tail 17) (tailInitial cpu)) from rfl,
    filled, clear, copying, padding, Bool.and_self]

theorem final_granted {base frame input digest : Addr} {code : List Op} (identified : roundCode = some code)
    (initial cpu : CPU) (message : ByteArray)
    (entry : FullBlockEntry base frame input digest message cpu (message.size / RATE_256))
    (payload : ReadBytes initial input message.size) (frameRead : ReadWords initial frame 54)
    (frameWrite : WriteWords initial frame 54)
    (scratchRead : ReadBytes initial (frame + 200#64) 136)
    (scratchWrite : WriteBytes initial (frame + 200#64) 136)
    (scratchWords : ReadWords initial (frame + 200#64) 17)
    (scratchZero : WriteWords initial (frame + 200#64) 17)
    (constant : ReadWords initial (base + 0x560#64) ROUNDS) :
    (dataTrace (finalBlockCode code (message.size % RATE_256)) cpu).all (allowed initial) = true := by
  obtain ⟨_, _, stages⟩ := run_final_block identified cpu message entry
  let guarded := runRoundCode blockGuard cpu
  have first := guard_granted initial cpu (entry.stack.symm ▸ frameRead)
  have address : scratchAddress guarded = frame + 200#64 := by rw [scratchAddress, stages.tailStack]
  have inputBytes : ReadBytes initial (guarded.reg 7#5) (message.size % RATE_256) := by
    intro i within
    change allowed initial (.read ((runRoundCode blockGuard cpu).reg 7#5 + BitVec.ofNat 64 i) .byte) = true
    rw [stages.tailSource, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply payload
    have := Nat.div_add_mod message.size RATE_256
    omega
  have tail := tail_granted initial guarded message stages.tail inputBytes (address.symm ▸ scratchRead)
    (address.symm ▸ scratchWrite) (address.symm ▸ scratchZero) (stages.tailStack.symm ▸ frameWrite)
  have block := block_granted identified initial (finalPrepared cpu (message.size % RATE_256))
    (finalLane message) 136 true stages.block (stages.blockSource.symm ▸ scratchWords)
    (stages.blockStack.symm ▸ frameRead) (stages.blockStack.symm ▸ frameWrite) constant
  dsimp only [guarded] at tail
  unfold finalPrepared at block
  simp only [finalBlockCode, dataTrace_append, runRoundCode_append, List.all_append, first, tail, block, Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem return_data (cpu : CPU) :
    let frame := cpu.reg 2#5
    let output := cpu.mem.read64 (wordAddress frame 53)
    dataTrace returnCode cpu =
      [.read (wordAddress frame 53) .double, .read (wordAddress frame 0) .double,
       .read (wordAddress frame 1) .double, .read (wordAddress frame 2) .double, .read (wordAddress frame 3) .double,
       .write (wordAddress output 0) .double, .write (wordAddress output 1) .double,
       .write (wordAddress output 2) .double, .write (wordAddress output 3) .double] := by
  simp (config := { decide := true }) [dataTrace, Op.dataOperands, returnCode, Op.step,
    HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Width.load, wordAddress]

theorem return_granted (initial cpu : CPU) (reads : ReadWords initial (cpu.reg 2#5) 54)
    (writes : WriteWords initial (cpu.mem.read64 (wordAddress (cpu.reg 2#5) 53)) 4) :
    (dataTrace returnCode cpu).all (allowed initial) = true := by
  rw [return_data]
  simp only [List.all_cons, List.all_nil, reads 53 (by decide), reads 0 (by decide), reads 1 (by decide),
    reads 2 (by decide), reads 3 (by decide), writes 0 (by decide), writes 1 (by decide),
    writes 2 (by decide), writes 3 (by decide), Bool.and_self]


end Crypto.Keccak256.RISCV64
