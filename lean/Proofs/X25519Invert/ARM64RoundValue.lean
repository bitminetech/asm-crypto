import Proofs.X25519Invert.ARM64Accumulator

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Mul (RepresentsProduct)

theorem table_stack (s : Arm64.State) {i : Nat} (fits : i < 255)
    (counter : s.readReg64 .x20 = BitVec.ofNat 64 i)
    (read : s.mem.canRead (tableAddress s i) 8 = true)
    (word : s.mem.read64 (tableAddress s i) = exponentWord (i / 64)) :
    let out := runDecoded exponentTest s
    out.sp = s.sp ∧ out.mem = s.mem := by
  let ready := runDecoded beforeExponentBranch s
  have facts := table_prefix_effect s fits counter read word
  have sp : ready.sp = s.sp := facts.2.2.2.2.1
  have mem : ready.mem = s.mem := facts.2.2.2.1
  change (execute skipProduct (execute variableShift ready)).sp = s.sp ∧
    (execute skipProduct (execute variableShift ready)).mem = s.mem
  rw [skip_effect]
  split <;> rw [shift_effect] <;> exact ⟨sp, mem⟩

theorem latch_stack (s : Arm64.State) :
    (runDecoded advanceRound s).sp = s.sp ∧ (runDecoded advanceRound s).mem = s.mem := by
  let decremented := execute (.addSubImm .W64 .SUBS .x20 .x20 1 false) s
  have unchanged : decremented.sp = s.sp ∧ decremented.mem = s.mem := by
    simp (config := {decide := true}) [decremented, execute, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setPState, Arm64.State.advancePC]
  change (execute (.bCond .GE (-56#64)) decremented).sp = s.sp ∧
    (execute (.bCond .GE (-56#64)) decremented).mem = s.mem
  change (if Arm64.ConditionHolds .GE decremented.pstate then
    decremented.setPC (decremented.pc + (-56#64)) else decremented.advancePC).sp = s.sp ∧
    (if Arm64.ConditionHolds .GE decremented.pstate then
    decremented.setPC (decremented.pc + (-56#64)) else decremented.advancePC).mem = s.mem
  split <;> exact unchanged

theorem round_product {base : BitVec 64} (s : Arm64.State) (i : Fin 255)
    (pc : s.pc = base + 0x44#64) (index : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : RoundResources s i) :
    savedInput (runRound s i) = savedInput s ∧
      ∃ squared : Words, RepresentsProduct (accumulator s).bytes (accumulator s).bytes squared.bytes ∧
        if exponent.testBit i.val then
          RepresentsProduct squared.bytes (savedInput s).bytes (accumulator (runRound s i)).bytes
        else accumulator (runRound s i) = squared := by
  obtain ⟨⟨_, square⟩, serial, product, squarePC, _, _, counter⟩ :=
    CallSite.square.runMultiply pc loaded mulLoaded live resources.square
  have first : RepresentsProduct (accumulator s).bytes (accumulator s).bytes
      (accumulator (productCall .square s)).bytes :=
    CallSite.square.accumulator_product s _ serial product
  have saved : savedInput (productCall .square s) = savedInput s :=
    CallSite.square.keeps_input s _ serial
  have atTable : (productCall .square s).pc = base + 0x54#64 := by
    rw [show (productCall .square s).pc = _ from squarePC, BitVec.add_assoc]
    rfl
  have stack : (afterSquare s).sp = (productCall .square s).sp ∧
      (afterSquare s).mem = (productCall .square s).mem :=
    table_stack _ i.isLt (counter.trans index) resources.tableRead resources.tableWord
  have stageValue : accumulator (afterSquare s) = accumulator (productCall .square s) := by
    simp only [accumulator, stack.1, stack.2]
  have stageInput : savedInput (afterSquare s) = savedInput s := by
    calc
      savedInput (afterSquare s) = savedInput (productCall .square s) := by
        simp only [savedInput, stack.1, stack.2]
      _ = savedInput s := saved
  have latch := latch_stack (afterProducts s i)
  have acc : accumulator (runRound s i) = accumulator (afterProducts s i) := by
    simp only [runRound, accumulator, latch.1, latch.2]
  have input : savedInput (runRound s i) = savedInput (afterProducts s i) := by
    simp only [runRound, savedInput, latch.1, latch.2]
  rw [acc, input]
  cases selected : exponent.testBit i.val
  · have same : afterProducts s i = afterSquare s := by simp only [afterProducts, selected, Bool.false_eq_true, if_false, if_true]
    simp only [selected, Bool.false_eq_true, if_false, same]
    exact ⟨stageInput, _, first, stageValue⟩
  · have same : afterProducts s i = productCall .multiply (afterSquare s) := by simp only [afterProducts, selected, Bool.false_eq_true, if_false, if_true]
    obtain ⟨⟨_, test⟩, branch⟩ := table_replay _ i.isLt atTable (counter.trans index)
      (square.keeps_code loaded) square.final_running resources.tableRead resources.tableWord
    have atCall : (afterSquare s).pc = base + 0x68#64 := by simpa only [selected, if_true] using branch
    have combined := square.append test
    obtain ⟨_, multiplySerial, multiplyProduct, _⟩ := CallSite.multiply.runMultiply atCall
      (combined.keeps_code loaded) (combined.keeps_code mulLoaded) combined.final_running
      (resources.multiply selected)
    have second := CallSite.multiply.accumulator_product (afterSquare s) _ multiplySerial multiplyProduct
    have preserved := CallSite.multiply.keeps_input (afterSquare s) _ multiplySerial
    simp only [selected, if_true, same]
    refine ⟨preserved.trans stageInput, _, first, ?_⟩
    change RepresentsProduct (accumulator (afterSquare s)).bytes (savedInput (afterSquare s)).bytes _ at second
    rwa [stageValue, stageInput] at second

end Crypto.X25519.Invert.ARM64
