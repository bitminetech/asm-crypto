import Proofs.Keccak256.ARM64RoundFrame
import Proofs.ARM64.ImportedMemoryLocality

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported
open EthLib.Cryptography.Hash.Keccak

def runRoundCode (code : List Arm64.Instr) (cpu : Arm64.State) : Arm64.State :=
  code.foldl (fun current instruction => Arm64.execInstWithSvc Arm64.noSyscalls instruction current) cpu

structure TableAccess (cpu : Arm64.State) (rc : UInt64) : Prop where
  read : cpu.mem.canRead (cpu.readReg64 .x6) 8 = true
  value : cpu.mem.read64 (cpu.readReg64 .x6) = rc.toBitVec
  outside : ∀ k : Fin 8, OutsideFrameWords cpu.sp (cpu.readReg64 .x6 + BitVec.ofNat 64 k.val)

def checkTableOrder : List (Arm64.Instr × List Assignment) → Bool
  | [] => true
  | (_, writes) :: tail =>
    (if tail.any (loadsConstant ∘ Prod.fst) then
      writes.all (fun command => decide (command.destination ≠ .register 6))
    else true) && checkTableOrder tail

instance (loc : Location) : Decidable (validLocation loc) := by
  cases loc <;> unfold validLocation <;> infer_instance

def readsValid (command : Assignment) : Bool :=
  command.term.reads.all fun place => decide (validLocation place)

private theorem runWords_append (rc : UInt64) (a b : List Assignment) (input : Location → UInt64) :
    runWords rc (a ++ b) input = runWords rc b (runWords rc a input) := by
  simp [runWords, List.foldl_append]

private theorem runWords_preserve (rc : UInt64) (code : List Assignment) (input : Location → UInt64)
    (place : Location) (keep : code.all (fun command => decide (command.destination ≠ place)) = true) :
    runWords rc code input place = input place := by
  induction code generalizing input with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at keep
    change runWords rc tail (replace input head.destination (head.term.eval input rc)) place = _
    rw [ih _ keep.2]
    simp [replace, Ne.symm (of_decide_eq_true keep.1)]

structure RoundFrame (code : List Arm64.Instr) (cpu out : Arm64.State) : Prop where
  stack : out.sp = cpu.sp
  status : out.status = cpu.status
  pc : out.pc = cpu.pc + BitVec.ofNat 64 (4 * code.length)
  access : RoundAccess out
  outside : ∀ p, OutsideFrameWords cpu.sp p → out.mem.cells p = cpu.mem.cells p

private theorem translated_length {code : List Arm64.Instr} {chunks : List (List Assignment)}
    (converted : code.mapM roundInstruction = some chunks) : code.length = chunks.length := by
  induction code generalizing chunks with
  | nil =>
    have zero : chunks = [] := (Option.some.inj converted).symm
    simp [zero]
  | cons head tail ih =>
    cases first : roundInstruction head with
    | none => simp [List.mapM_cons, first] at converted
    | some writes =>
      cases rest : tail.mapM roundInstruction with
      | none => simp [List.mapM_cons, first, rest] at converted
      | some remaining =>
        have joined : writes :: remaining = chunks := by
          simpa [List.mapM_cons, first, rest, pure] using converted
        rw [← joined, List.length_cons, List.length_cons, ih rest]

set_option maxRecDepth 4096 in
theorem runRoundCode_words {code : List Arm64.Instr} {chunks : List (List Assignment)}
    (converted : code.mapM roundInstruction = some chunks)
    (order : checkTableOrder (code.zip chunks) = true)
    (reads : chunks.flatten.all readsValid = true) {cpu : Arm64.State} {rc : UInt64}
    (access : RoundAccess cpu) (table : code.any loadsConstant = true → TableAccess cpu rc) :
    let out := runRoundCode code cpu
    RoundFrame code cpu out ∧
      ∀ loc, validLocation loc →
        readWord cpu.sp out loc = runWords rc chunks.flatten (readWord cpu.sp cpu) loc := by
  induction code generalizing chunks cpu with
  | nil =>
    have empty : chunks = [] := (Option.some.inj converted).symm
    subst chunks
    exact ⟨⟨rfl, rfl, (BitVec.add_zero _).symm, access, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | cons head tail ih =>
    cases first : roundInstruction head with
    | none => simp [List.mapM_cons, first] at converted
    | some headCommands =>
      cases rest : tail.mapM roundInstruction with
      | none => simp [List.mapM_cons, first, rest] at converted
      | some tailCommands =>
        have shape : headCommands :: tailCommands = chunks := by
          simpa [List.mapM_cons, first, rest, pure] using converted
        subst chunks
        simp only [List.zip_cons_cons, checkTableOrder, Bool.and_eq_true] at order
        simp only [List.flatten_cons, List.all_append, Bool.and_eq_true] at reads
        let next := Arm64.execInstWithSvc Arm64.noSyscalls head cpu
        have tableForHead : ConstantAccess cpu rc head := by
          intro needed
          have ready := table (by simp [needed])
          exact ⟨ready.read, ready.value⟩
        have frame : StepFrame cpu next := roundInstruction_frame cpu access rc tableForHead first
        have effect (loc : Location) (valid : validLocation loc) :
            readWord cpu.sp next loc = runWords rc headCommands (readWord cpu.sp cpu) loc :=
          roundInstruction_exec cpu access rc tableForHead first valid
        have tableForTail (needed : tail.any loadsConstant = true) : TableAccess next rc := by
          have ready := table (by simp [needed])
          have keep := order.1
          rw [show (tail.zip tailCommands).any (loadsConstant ∘ Prod.fst) = true by
            rw [← List.any_map, List.map_fst_zip (Nat.le_of_eq (translated_length rest))]
            exact needed, if_pos rfl] at keep
          have pointer := effect (.register 6) (by decide)
          rw [runWords_preserve _ _ _ _ keep] at pointer
          have same : next.readReg64 .x6 = cpu.readReg64 .x6 := congrArg UInt64.toBitVec pointer
          have cells (k : Fin 8) :
              next.mem.cells (cpu.readReg64 .x6 + BitVec.ofNat 64 k.val) =
              cpu.mem.cells (cpu.readReg64 .x6 + BitVec.ofNat 64 k.val) :=
            frame.outside _ (ready.outside k)
          refine ⟨?_, ?_, ?_⟩
          · rw [same, canRead_cells_eq next.mem cpu.mem _ _]
            · exact ready.read
            · intro offset bound
              exact cells ⟨offset, bound⟩
          · rw [same, Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ cells]
            exact ready.value
          · rw [same, frame.stack]
            exact ready.outside
        obtain ⟨finish, computes⟩ := ih rest order.2 reads.2 frame.access tableForTail
        change RoundFrame (head :: tail) cpu (runRoundCode tail next) ∧ _
        refine ⟨⟨finish.stack.trans frame.stack, finish.status.trans frame.status, ?_, finish.access, ?_⟩, ?_⟩
        · rw [finish.pc, frame.pc, List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
          congr 1
          exact BitVec.add_comm _ _
        · intro p outside
          apply (finish.outside p (by rwa [frame.stack])).trans
          exact frame.outside p outside
        · intro loc valid
          rw [List.flatten_cons, runWords_append]
          change readWord cpu.sp (runRoundCode tail next) loc = _
          rw [← frame.stack, computes loc valid, frame.stack]
          apply runWords_congr rc tailCommands.flatten validLocation _ _ valid
          · intro cmd member place read
            exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp reads.2 cmd member) place read)
          · exact effect

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem checkedOrder : (do
    let code ← roundCode
    let commands ← code.mapM roundInstruction
    return checkTableOrder (code.zip commands) && commands.flatten.all readsValid
    : Option Bool).getD false = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem checkedCounter : (roundProgram.map fun steps =>
    decide (runSymbolic steps WordExpr.initial (.register 5) = .initial (.register 5)) &&
    decide (runSymbolic steps WordExpr.initial (.register 6) = .add (.initial (.register 6)) (.literal 8))
    ).getD false = true := by decide +kernel

def savedRegister (index : Nat) : Prop := index < 5 ∨ 18 ≤ index ∧ index < 31

instance (index : Nat) : Decidable (savedRegister index) := by
  unfold savedRegister
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem checkedRoundRegisters :
    (roundProgram.map fun steps => ((List.range 5) ++ (List.range 13).map (18 + ·)).all fun i =>
      steps.all (fun command : Assignment => decide (command.destination ≠ Location.register i))).getD false = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem native_round (cpu : Arm64.State) (i : Fin ROUNDS)
    (access : RoundAccess cpu) (table : TableAccess cpu RC[i]) :
    ∃ code, roundCode = some code ∧
      RoundFrame code cpu (runRoundCode code cpu) ∧
      (runRoundCode code cpu).readReg64 .x5 = cpu.readReg64 .x5 ∧
      (runRoundCode code cpu).readReg64 .x6 = cpu.readReg64 .x6 + 8#64 ∧
      (∀ i, savedRegister i →
        (runRoundCode code cpu).readReg64 (.gpr (BitVec.ofNat 5 i)) = cpu.readReg64 (.gpr (BitVec.ofNat 5 i))) ∧
      (ofLanes (fun lane => readWord cpu.sp (runRoundCode code cpu) (.stack lane)) =
        round i (ofLanes (fun lane => readWord cpu.sp cpu (.stack lane)))) := by
  obtain ⟨steps, computed, result⟩ := round_computes (readWord cpu.sp cpu) i
  cases found : roundCode with
  | none => simp [roundProgram, found] at computed
  | some code =>
    cases translated : code.mapM roundInstruction with
    | none => simp [roundProgram, found, translated] at computed
    | some chunks =>
      have eq : chunks.flatten = steps := by simpa [roundProgram, found, translated, pure] using computed
      have checked := checkedOrder
      simp only [found, translated, bind, Option.bind_some, pure, Option.getD_some, Bool.and_eq_true] at checked
      obtain ⟨frame, words⟩ := runRoundCode_words translated checked.1 checked.2 access (fun _ => table)
      have counters := checkedCounter
      rw [computed] at counters
      simp only [Option.map_some, Option.getD_some, Bool.and_eq_true] at counters
      have symbolic (loc : Location) (valid : validLocation loc) :
          readWord cpu.sp (runRoundCode code cpu) loc =
            (runSymbolic steps WordExpr.initial loc).eval (readWord cpu.sp cpu) RC[i] := by
        rw [words loc valid, eq, runSymbolic_eval]
        rfl
      refine ⟨code, rfl, frame, ?_, ?_, ?_, ?_⟩
      · have effect := symbolic (.register 5) (by decide)
        rw [of_decide_eq_true counters.1] at effect
        exact congrArg UInt64.toBitVec effect
      · have effect := symbolic (.register 6) (by decide)
        rw [of_decide_eq_true counters.2] at effect
        simpa only [WordExpr.eval, readWord, UInt64.toBitVec_add, UInt64.toBitVec_ofBitVec] using
          congrArg UInt64.toBitVec effect
      · intro j kept
        have covered : j < 31 := by unfold savedRegister at kept; omega
        have cert := checkedRoundRegisters
        rw [computed] at cert
        simp only [Option.map_some, Option.getD_some] at cert
        have member : j ∈ (List.range 5) ++ (List.range 13).map (18 + ·) := by
          rcases kept with low | high
          · exact List.mem_append_left _ (List.mem_range.mpr low)
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨j - 18, List.mem_range.mpr (by omega), by omega⟩)
        have effect := words (.register j) covered
        rw [eq, runWords_preserve _ _ _ _ (List.all_eq_true.mp cert j member)] at effect
        exact congrArg UInt64.toBitVec effect
      · rw [← result, ← eq]
        unfold ofLanes
        congr 1 <;> apply words <;> decide

end Crypto.Keccak256.ARM64
