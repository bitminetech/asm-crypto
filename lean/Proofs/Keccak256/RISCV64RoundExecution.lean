import Proofs.Keccak256.RISCV64Round

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr Reg CPU)
open Crypto.ARM64.Imported (write64_cells_outside address_reconstruct)
open EthLib.Cryptography.Hash.Keccak

/-- Read the word view used by the round proof from the actual CPU. The
stack pointer is the fixed base of the two lane arrays for this round. -/
def readWord (frame : Addr) (cpu : CPU) : Location → UInt64
  | .stack word => UInt64.ofBitVec (cpu.mem.read64 (wordAddress frame word))
  | .register n => UInt64.ofBitVec (cpu.reg (BitVec.ofNat 5 n))

def validLocation : Location → Prop
  | .stack word => word < 50
  | .register index => index < 32

@[simp] theorem readWord_advance (frame : Addr) (cpu : CPU) (bytes : Nat) :
    readWord frame (cpu.advance bytes) = readWord frame cpu := by
  funext loc
  cases loc <;> rfl

@[simp] theorem registerTerm_eval (frame : Addr) (cpu : CPU) (rc : UInt64) (r : Reg) :
    (reg r).eval (readWord frame cpu) rc = UInt64.ofBitVec (cpu.reg r) := by
  by_cases z : r = 0#5
  · subst r
    rfl
  · simp [reg, z, Term.eval, readWord, slot]

theorem readWord_put (frame : Addr) (cpu : CPU) {d : Reg} (nonzero : d ≠ 0#5)
    (value : Addr) (loc : Location) (valid : validLocation loc) :
    readWord frame (cpu.put d value) loc =
      replace (readWord frame cpu) (slot d) (UInt64.ofBitVec value) loc := by
  cases loc with
  | stack word => rfl
  | register n =>
    have nBound : n < 32 := valid
    have bits : (BitVec.ofNat 5 n).toNat = n := by
      simpa using Nat.mod_eq_of_lt nBound
    have equal : BitVec.ofNat 5 n = d ↔ n = d.toNat := by
      rw [← BitVec.toNat_inj, bits]
    by_cases same : n = d.toNat
    · simp [readWord, replace, slot, same, nonzero]
    · by_cases z : BitVec.ofNat 5 n = 0#5
      · simp [readWord, replace, slot, same, z, Crypto.RISCV64.CPU.reg]
      · simp [readWord, replace, slot, same, equal, z]

theorem readWord_store (frame : Addr) (cpu : CPU) (value : Addr) {word : Nat}
    (bound : word < 50) (loc : Location) (valid : validLocation loc) :
    readWord frame (cpu.write (cpu.mem.write64 (wordAddress frame word) value)) loc =
      replace (readWord frame cpu) (.stack word) (UInt64.ofBitVec value) loc := by
  cases loc with
  | register n => rfl
  | stack i =>
    simp only [readWord, Crypto.RISCV64.memory_write, readWord_write_word _ _ _ valid bound,
      replace, Location.stack.injEq]
    split <;> rfl

private theorem leftShift (x : Addr) (n : BitVec 6) :
    UInt64.ofBitVec (x <<< n.toNat) = UInt64.ofBitVec x <<< n.toNat.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  change x <<< n.toNat = x <<< (n.toNat.toUInt64 % 64).toBitVec.toNat
  simp [Nat.mod_eq_of_lt n.isLt, UInt64.toNat_ofNat']

private theorem rightShift (x : Addr) (n : BitVec 6) :
    UInt64.ofBitVec (x >>> n.toNat) = UInt64.ofBitVec x >>> n.toNat.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  change x >>> n.toNat = x >>> (n.toNat.toUInt64 % 64).toBitVec.toNat
  simp [Nat.mod_eq_of_lt n.isLt, UInt64.toNat_ofNat']

private theorem stack_decoded {offset : Addr} {loc : Location} (h : stack offset = some loc) :
    ∃ n, loc = .stack n ∧ n < 50 ∧ BitVec.ofNat 64 (8 * n) = offset := by
  cases found : stackWord offset with
  | none => simp [stack, found] at h
  | some n =>
    have eq : .stack n = loc := by simpa [stack, found] using h
    exact ⟨n, eq.symm, stackWord_offset found⟩

private theorem slot_nonzero {d : Reg} (h : slot d ≠ .register 0) : d ≠ 0#5 := by
  intro eq
  subst d
  exact h rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4400000 in
/-- A supported decoded round instruction has the word effect used by the
symbolic proof. The iota load is read from the CPU's actual table address. -/
theorem roundInstruction_exec (cpu : CPU) (frame : Addr) (rc : UInt64)
    (stackPointer : cpu.reg 2#5 = frame) (tableWord : cpu.mem.read64 (cpu.reg 17#5) = rc.toBitVec)
    {instr : Op} {command : Assignment} (decoded : roundInstruction instr = some command)
    (dest : command.destination ≠ .register 0) {loc : Location} (valid : validLocation loc) :
    readWord frame (instr.step cpu) loc = runWords rc [command] (readWord frame cpu) loc := by
  cases instr with
  | xorImmediate d r imm =>
    by_cases mask : imm = BitVec.allOnes 64
    · subst imm
      have h : (⟨slot d, .not (reg r)⟩ : Assignment) = command := by
        simpa [roundInstruction] using decoded
      subst command
      rw [Op.step, BitVec.xor_allOnes, readWord_put frame _ (slot_nonzero dest) _ _ valid]
      simp [runWords, Term.eval]
      all_goals rfl
    · have different : imm ≠ 0xffffffffffffffff#64 := mask
      simp [roundInstruction, different] at decoded
  | core core =>
    cases core with
    | sub | lui | jal => simp [roundInstruction] at decoded
    | scalar i =>
      rcases i with ⟨op, width⟩
      cases op with
      | load w d base off =>
        cases w <;> try (simp [roundInstruction] at decoded)
        by_cases onStack : base = 2#5
        · subst base
          cases address : stack off with
          | none => simp [roundInstruction, address] at decoded
          | some cell =>
            have h : (⟨slot d, .read cell⟩ : Assignment) = command := by
              simpa [roundInstruction, address] using decoded
            subst command
            obtain ⟨n, rfl, _, atOffset⟩ := stack_decoded address
            change readWord frame ((cpu.advance width).put d (cpu.mem.read64 (cpu.reg 2#5 + off))) loc = _
            rw [readWord_put frame _ (slot_nonzero dest) _ _ valid, readWord_advance,
              stackPointer, ← atOffset]
            rfl
        · by_cases fromTable : base = 17#5 ∧ off = 0#64
          · rcases fromTable with ⟨rfl, rfl⟩
            have h : (⟨slot d, .roundConstant⟩ : Assignment) = command := by
              simpa [roundInstruction] using decoded
            subst command
            change readWord frame ((cpu.advance width).put d (cpu.mem.read64 (cpu.reg 17#5 + 0#64))) loc = _
            rw [readWord_put frame _ (slot_nonzero dest) _ _ valid, readWord_advance,
              BitVec.add_zero, tableWord]
            cases rc
            rfl
          · simp [roundInstruction, onStack, fromTable] at decoded
      | store w r base off =>
        cases w <;> try (simp [roundInstruction] at decoded)
        by_cases onStack : base = 2#5
        · subst base
          cases address : stack off with
          | none => simp [roundInstruction, address] at decoded
          | some cell =>
            have h : (⟨cell, reg r⟩ : Assignment) = command := by
              simpa [roundInstruction, address] using decoded
            subst command
            obtain ⟨n, rfl, bound, atOffset⟩ := stack_decoded address
            change readWord frame ((cpu.advance width).write
              (cpu.mem.write64 (cpu.reg 2#5 + off) (cpu.reg r))) loc = _
            rw [stackPointer, ← atOffset]
            change readWord frame ((cpu.advance width).write
              ((cpu.advance width).mem.write64 (wordAddress frame n) (cpu.reg r))) loc = _
            rw [readWord_store frame _ _ bound loc valid, readWord_advance]
            simp [runWords]
        · simp [roundInstruction, onStack] at decoded
      | add d a b =>
        by_cases isMove : a = 0#5
        · subst a
          have h : (⟨slot d, reg b⟩ : Assignment) = command := by
            simpa [roundInstruction] using decoded
          subst command
          change readWord frame ((cpu.advance width).put d (cpu.reg 0#5 + cpu.reg b)) loc = _
          rw [show cpu.reg 0#5 = 0#64 from rfl, BitVec.zero_add,
            readWord_put frame _ (slot_nonzero dest) _ _ valid, readWord_advance]
          simp [runWords]
        · simp [roundInstruction, isMove] at decoded
      | and d a b | xor d a b | or d a b =>
        simp only [roundInstruction, Option.some.injEq] at decoded
        subst command
        simp [Op.step, HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
          readWord_put frame _ (slot_nonzero dest) _ _ valid, runWords, Term.eval]
        all_goals rfl
      | slli d a n | srli d a n =>
        simp only [roundInstruction, Option.some.injEq] at decoded
        subst command
        simp [Op.step, HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
          readWord_put frame _ (slot_nonzero dest) _ _ valid, runWords, Term.eval, leftShift, rightShift]
      | _ => simp [roundInstruction] at decoded

def keepsRoundPointers (command : Assignment) : Bool :=
  decide (command.destination ≠ .register 0 ∧ command.destination ≠ .register 2 ∧
    command.destination ≠ .register 17)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem checkedRoundPointers : (roundProgram.map fun commands =>
    commands.all keepsRoundPointers).getD false = true := by
  decide +kernel

theorem memory_outside_stack (cpu : CPU) (instruction : Op) (command : Assignment)
    (decoded : roundInstruction instruction = some command) (p : Addr)
    (outside : ∀ word < 50, ∀ i : Fin 8, p ≠ wordAddress (cpu.reg 2#5) word + BitVec.ofNat 64 i.val) :
    (instruction.step cpu).mem.cells p = cpu.mem.cells p := by
  cases instruction with
  | xorImmediate => rfl
  | core i =>
    cases i with
    | sub | lui | jal => rfl
    | scalar x =>
      rcases x with ⟨operation, count⟩
      cases operation with
      | store w r base offset =>
        cases w <;> try (simp [roundInstruction] at decoded)
        by_cases onStack : base = 2#5
        · subst base
          cases address : stack offset with
          | none => simp [roundInstruction, address] at decoded
          | some cell =>
            obtain ⟨word, rfl, fit, atOffset⟩ := stack_decoded address
            change (cpu.mem.write64 (cpu.reg 2#5 + offset) (cpu.reg r)).cells p = _
            rw [← atOffset]
            apply write64_cells_outside
            by_contra! hit
            let j : Fin 8 := ⟨(p - wordAddress (cpu.reg 2#5) word).toNat, hit⟩
            exact outside word fit j (address_reconstruct _ _).symm
        · simp [roundInstruction, onStack] at decoded
      | branch t a b imm =>
        change (if t.taken (cpu.reg a) (cpu.reg b) then
          { cpu with pc := cpu.pc + imm } else cpu.advance count).mem.cells p = _
        split <;> rfl
      | _ => rfl

structure RoundTable (cpu : CPU) (frame pointer : Addr) (rc : UInt64) : Prop where
  stack : cpu.reg 2#5 = frame
  pointerAt : cpu.reg 17#5 = pointer
  value : cpu.mem.read64 pointer = rc.toBitVec
  disjoint : ∀ i : Fin 8, ∀ word < 50, ∀ j : Fin 8,
    pointer + BitVec.ofNat 64 i.val ≠ wordAddress frame word + BitVec.ofNat 64 j.val

theorem RoundTable.after_instruction {cpu : CPU} {frame pointer : Addr} {rc : UInt64}
    (entry : RoundTable cpu frame pointer rc) {instruction : Op} {command : Assignment}
    (decoded : roundInstruction instruction = some command) (stable : keepsRoundPointers command = true) :
    RoundTable (instruction.step cpu) frame pointer rc := by
  have reading : cpu.mem.read64 (cpu.reg 17#5) = rc.toBitVec := by rw [entry.pointerAt, entry.value]
  have untouched : command.destination ≠ .register 0 ∧ command.destination ≠ .register 2 ∧
      command.destination ≠ .register 17 := of_decide_eq_true stable
  have register (i : Nat) (bound : i < 32) (unchanged : command.destination ≠ .register i) :
      (instruction.step cpu).reg (BitVec.ofNat 5 i) = cpu.reg (BitVec.ofNat 5 i) := by
    have valid : validLocation (.register i) := bound
    have effect := roundInstruction_exec cpu frame rc entry.stack reading decoded untouched.1 valid
    simp only [runWords, List.foldl_cons, List.foldl_nil, replace, if_neg (Ne.symm unchanged), readWord]
      at effect
    exact congrArg UInt64.toBitVec effect
  refine ⟨(register 2 (by decide) untouched.2.1).trans entry.stack,
    (register 17 (by decide) untouched.2.2).trans entry.pointerAt, ?_, entry.disjoint⟩
  have memory : (instruction.step cpu).mem.read64 pointer = cpu.mem.read64 pointer := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    exact memory_outside_stack cpu instruction command decoded _
      (by rw [entry.stack]; exact entry.disjoint i)
  exact memory.trans entry.value

instance (loc : Location) : Decidable (validLocation loc) := by
  cases loc <;> unfold validLocation <;> infer_instance

def supportedReads (command : Assignment) : Bool :=
  command.term.reads.all fun loc => decide (validLocation loc)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem checkedRoundReads : (roundProgram.map fun commands =>
    commands.all supportedReads).getD false = true := by
  decide +kernel

def runRoundCode (instructions : List Op) (cpu : CPU) : CPU :=
  instructions.foldl (fun state instruction => instruction.step state) cpu

theorem runRoundCode_append (first second : List Op) (cpu : CPU) :
    runRoundCode (first ++ second) cpu = runRoundCode second (runRoundCode first cpu) := by
  simp [runRoundCode, List.foldl_append]

def OutsideFrameWords (frame p : Addr) : Prop :=
  ∀ word < 50, ∀ i : Fin 8, p ≠ wordAddress frame word + BitVec.ofNat 64 i.val

theorem runRoundCode_words {instructions : List Op} {commands : List Assignment}
    (decoded : instructions.mapM roundInstruction = some commands)
    (pointers : commands.all keepsRoundPointers = true)
    (reads : commands.all supportedReads = true) {cpu : CPU} {frame pointer : Addr} {rc : UInt64}
    (entry : RoundTable cpu frame pointer rc) :
    RoundTable (runRoundCode instructions cpu) frame pointer rc ∧
      (∀ loc, validLocation loc →
        readWord frame (runRoundCode instructions cpu) loc = runWords rc commands (readWord frame cpu) loc) ∧
      (∀ p, OutsideFrameWords frame p → (runRoundCode instructions cpu).mem.cells p = cpu.mem.cells p) := by
  induction instructions generalizing commands cpu with
  | nil =>
    have empty : commands = [] := by simpa using (Option.some.inj decoded).symm
    subst commands
    exact ⟨entry, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons head tail ih =>
    cases first : roundInstruction head with
    | none => simp [List.mapM_cons, first] at decoded
    | some command =>
      cases rest : tail.mapM roundInstruction with
      | none => simp [List.mapM_cons, first, rest] at decoded
      | some later =>
        have shape : command :: later = commands := by
          simpa [List.mapM_cons, first, rest, pure] using decoded
        subst commands
        simp only [List.all_cons, Bool.and_eq_true] at pointers reads
        have next := entry.after_instruction first pointers.1
        obtain ⟨ready, evaluation, outside⟩ := ih rest pointers.2 reads.2 next
        change RoundTable (runRoundCode tail (head.step cpu)) frame pointer rc ∧ _
        refine ⟨ready, ?_, ?_⟩
        · intro loc allowed
          change readWord frame (runRoundCode tail (head.step cpu)) loc =
            runWords rc later (replace (readWord frame cpu) command.destination
              (command.term.eval (readWord frame cpu) rc)) loc
          rw [evaluation loc allowed]
          have readValid (op : Assignment) (inCode : op ∈ later) (place : Location) (read : place ∈ op.term.reads) :
              validLocation place :=
            of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp reads.2 op inCode) place read)
          apply runWords_congr rc later validLocation readValid _ allowed
          intro place present
          have tableWord : cpu.mem.read64 (cpu.reg 17#5) = rc.toBitVec := by rw [entry.pointerAt, entry.value]
          have usable : command.destination ≠ .register 0 :=
            (of_decide_eq_true (p := command.destination ≠ .register 0 ∧
              command.destination ≠ .register 2 ∧ command.destination ≠ .register 17) pointers.1).1
          exact roundInstruction_exec cpu frame rc entry.stack tableWord first usable present
        · intro p external
          exact (outside p external).trans (memory_outside_stack cpu head command first p (by
            rw [entry.stack]
            exact external))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem native_round (cpu : CPU) (frame pointer : Addr) (i : Fin ROUNDS)
    (entry : RoundTable cpu frame pointer RC[i]) :
    ∃ instructions, roundCode = some instructions ∧
      RoundTable (runRoundCode instructions cpu) frame pointer RC[i] ∧
      (ofLanes (fun lane => readWord frame (runRoundCode instructions cpu) (.stack lane)) =
        round i (ofLanes (fun lane => readWord frame cpu (.stack lane)))) ∧
      (∀ p, OutsideFrameWords frame p → (runRoundCode instructions cpu).mem.cells p = cpu.mem.cells p) := by
  obtain ⟨commands, inspected, computes⟩ := round_computes (readWord frame cpu) i
  have pointers := checkedRoundPointers
  have reads := checkedRoundReads
  rw [inspected] at pointers reads
  cases available : roundCode with
  | none => simp [roundProgram, available] at inspected
  | some instructions =>
    have matched : instructions.mapM roundInstruction = some commands := by
      simpa [roundProgram, available] using inspected
    obtain ⟨ready, evaluation, outside⟩ := runRoundCode_words matched pointers reads entry
    refine ⟨instructions, rfl, ready, ?_, outside⟩
    refine Eq.trans ?_ computes
    unfold ofLanes
    congr 1 <;> apply evaluation <;> decide

end Crypto.Keccak256.RISCV64
