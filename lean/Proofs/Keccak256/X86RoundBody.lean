import Proofs.Keccak256.X86RoundExecution

namespace Crypto.Keccak256.X86_64

open X86
open EthLib.Cryptography.Hash.Keccak
open Crypto.X86_64 (byteView byteView_read64)

structure RoundEntry (cpu : Cpu) (frame pointer timer : Val) (rc : UInt64) : Prop where
  stack : cpu.regs.get .rsp = frame
  table : cpu.regs.get .rsi = pointer
  counter : cpu.regs.get .rcx = timer
  running : cpu.stopped = false
  constant : cpu.mem.readSize .q pointer = rc.toBitVec
  outside : ∀ i : Fin 8, OutsideFrameWords frame (pointer + BitVec.ofNat 64 i.val)

def preservesPointers (command : Assignment) : Bool :=
  decide (command.destination ≠ .register (GPR.index .rsp).val ∧
    command.destination ≠ .register (GPR.index .rsi).val ∧
    command.destination ≠ .register (GPR.index .rcx).val)

instance (loc : Location) : Decidable (validLocation loc) := by
  cases loc <;> unfold validLocation <;> infer_instance

def supportedReads (command : Assignment) : Bool :=
  command.term.reads.all fun place => decide (validLocation place)

private theorem read_register (cpu : Cpu) (frame : Val) (r : GPR) :
    readWord frame cpu (.register r.index.val) = UInt64.ofBitVec (cpu.regs.get r) := by
  have same : Fin.ofNat 16 r.index.val = r.index := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt r.index.isLt
  simp [readWord, same, GPR.ofIndex_index]

theorem RoundEntry.next {cpu : Cpu} {frame pointer timer : Val} {rc : UInt64}
    (entry : RoundEntry cpu frame pointer timer rc) {instruction : Instr} {command : Assignment}
    (converted : roundInstruction instruction = some command)
    (pointers : preservesPointers command = true) :
    RoundEntry (X86.step instruction cpu) frame pointer timer rc ∧
    StepFrame cpu (X86.step instruction cpu) (cpu.rip + BitVec.ofNat 64 instruction.len) := by
  have constant : cpu.mem.readSize .q (cpu.regs.get .rsi) = rc.toBitVec :=
    entry.table.symm ▸ entry.constant
  have unchanged : command.destination ≠ .register (GPR.index .rsp).val ∧
      command.destination ≠ .register (GPR.index .rsi).val ∧
      command.destination ≠ .register (GPR.index .rcx).val := of_decide_eq_true pointers
  have register (r : GPR) (kept : command.destination ≠ .register r.index.val) :
      (X86.step instruction cpu).regs.get r = cpu.regs.get r := by
    have valid : validLocation (.register r.index.val) := r.index.isLt
    have value := (roundInstruction_exec cpu rc entry.running constant converted valid).2
    simp only [runWords, List.foldl_cons, List.foldl_nil, replace, if_neg (Ne.symm kept), read_register] at value
    exact congrArg UInt64.toBitVec value
  have effects := (roundInstruction_exec cpu rc entry.running constant converted
    (show validLocation (.stack 0) by decide)).1
  refine ⟨⟨(register _ unchanged.1).trans entry.stack, (register _ unchanged.2.1).trans entry.table,
    (register _ unchanged.2.2).trans entry.counter,
    effects.running.trans entry.running, ?_, entry.outside⟩, effects⟩
  rw [← entry.constant, byteView_read64, byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  have cells := effects.outside _ (by rw [entry.stack]; exact entry.outside i)
  simp only [byteView, Arm64.Memory.ofFn]
  exact congrArg (fun b => some (none, b)) cells

def runRoundCode (code : List Instr) (cpu : Cpu) : Cpu :=
  code.foldl (fun current instruction => X86.step instruction current) cpu

set_option maxRecDepth 4096 in
theorem runRoundCode_words {code : List Instr} {commands : List Assignment}
    (converted : code.mapM roundInstruction = some commands)
    (pointers : commands.all preservesPointers = true)
    (reads : commands.all supportedReads = true) {cpu : Cpu} {frame pointer timer : Val} {rc : UInt64}
    (entry : RoundEntry cpu frame pointer timer rc) :
    let out := runRoundCode code cpu
    RoundEntry out frame pointer timer rc ∧
      out.rip = cpu.rip + BitVec.ofNat 64 (code.map Instr.len).sum ∧
      out.flags.df = cpu.flags.df ∧
      (∀ p, OutsideFrameWords frame p → out.mem.read p = cpu.mem.read p) ∧
      (∀ loc, validLocation loc →
        readWord frame out loc = runWords rc commands (readWord frame cpu) loc) := by
  induction code generalizing commands cpu with
  | nil =>
    have empty : commands = [] := (Option.some.inj converted).symm
    subst commands
    exact ⟨entry, (BitVec.add_zero _).symm, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons head tail ih =>
    cases first : roundInstruction head with
    | none => simp [List.mapM_cons, first] at converted
    | some assignment =>
      cases rest : tail.mapM roundInstruction with
      | none => simp [List.mapM_cons, first, rest] at converted
      | some later =>
        have list : assignment :: later = commands := by
          simpa [List.mapM_cons, first, rest, pure] using converted
        subst commands
        simp only [List.all_cons, Bool.and_eq_true] at pointers reads
        let middle := X86.step head cpu
        obtain ⟨next, effects⟩ := entry.next first pointers.1
        obtain ⟨after, codePc, df, codeMemory, codeWords⟩ := ih rest pointers.2 reads.2 next
        change RoundEntry (runRoundCode tail middle) frame pointer timer rc ∧ _ ∧ _ ∧ _ ∧ _
        refine ⟨after, ?_, df.trans effects.direction, ?_, ?_⟩
        · change (runRoundCode tail (X86.step head cpu)).rip = _
          rw [codePc, effects.rip, List.map_cons, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]
        · intro p outside
          exact (codeMemory p outside).trans (effects.outside p (by rw [entry.stack]; exact outside))
        · intro loc valid
          change readWord frame (runRoundCode tail (X86.step head cpu)) loc = _
          rw [codeWords _ valid]
          apply runWords_congr rc later validLocation _ _ valid
          · intro cmd member place readable
            exact of_decide_eq_true
              (List.all_eq_true.mp (List.all_eq_true.mp reads.2 cmd member) place readable)
          · intro place allowed
            have constant : cpu.mem.readSize .q (cpu.regs.get .rsi) = rc.toBitVec := by
              rw [entry.table, entry.constant]
            rw [← entry.stack]
            exact (roundInstruction_exec cpu rc entry.running constant first allowed).2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem checkedRound : (roundProgram.map fun commands =>
    commands.all preservesPointers && commands.all supportedReads).getD false = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem native_round (cpu : Cpu) (frame pointer timer : Val) (i : Fin ROUNDS)
    (entry : RoundEntry cpu frame pointer timer RC[i]) :
    ∃ code, roundCode = some code ∧
      RoundEntry (runRoundCode code cpu) frame pointer timer RC[i] ∧
      (runRoundCode code cpu).rip = cpu.rip + BitVec.ofNat 64 (code.map Instr.len).sum ∧
      (runRoundCode code cpu).flags.df = cpu.flags.df ∧
      (∀ p, OutsideFrameWords frame p → (runRoundCode code cpu).mem.read p = cpu.mem.read p) ∧
      ofLanes (fun lane => readWord frame (runRoundCode code cpu) (.stack lane)) =
        round i (ofLanes (fun lane => readWord frame cpu (.stack lane))) := by
  obtain ⟨steps, computed, evaluates⟩ := round_computes (readWord frame cpu) i
  have checked := checkedRound
  rw [computed] at checked
  cases found : roundCode with
  | none => simp [roundProgram, found] at computed
  | some code =>
    have translated : code.mapM roundInstruction = some steps := by
      simpa [roundProgram, found] using computed
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true] at checked
    obtain ⟨after, pc, df, memory, words⟩ := runRoundCode_words translated checked.1 checked.2 entry
    refine ⟨code, rfl, after, pc, df, memory, ?_⟩
    rw [← evaluates]
    unfold ofLanes
    congr 1 <;> apply words <;> decide

end Crypto.Keccak256.X86_64
