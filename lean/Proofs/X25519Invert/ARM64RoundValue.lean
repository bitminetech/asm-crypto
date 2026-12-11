import Proofs.X25519Invert.ARM64Accumulator

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.X25519.Mul (reduceProduct)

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
  change (execute (.bCond .GE (-76#64)) decremented).sp = s.sp ∧
    (execute (.bCond .GE (-76#64)) decremented).mem = s.mem
  change (if Arm64.ConditionHolds .GE decremented.pstate then
    decremented.setPC (decremented.pc + (-76#64)) else decremented.advancePC).sp = s.sp ∧
    (if Arm64.ConditionHolds .GE decremented.pstate then
    decremented.setPC (decremented.pc + (-76#64)) else decremented.advancePC).mem = s.mem
  split <;> exact unchanged

theorem table_saved_reg (s : Arm64.State) (r : BitVec 5)
    (held : nativeSaved r.toNat = true) (ne : r ≠ 9#5) :
    (runDecoded exponentTest s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let ready := runDecoded beforeExponentBranch s
  have frame := decoded_register_frame nativeSaved beforeExponentBranch s (by decide +kernel)
  have saved := frame.regs r held
  change (execute skipProduct (execute variableShift ready)).readReg64 (.gpr r) = _
  rw [skip_effect]
  have shifted : (execute variableShift ready).readReg64 (.gpr r) = ready.readReg64 (.gpr r) := by
    rw [shift_effect, reg_advance]
    change (ready.writeReg64 (.gpr 9#5) _).readReg64 (.gpr r) = _
    by_cases z : r = 31#5
    · subst r; rfl
    · rw [reg_write_gpr]
      simp only [z, ne, show (9#5 : BitVec 5) ≠ 31#5 by decide, if_false]
  split
  · rw [reg_advance, shifted]
    exact saved
  · rw [reg_set_pc, shifted]
    exact saved

theorem latch_keeps_pointer (s : Arm64.State) :
    (runDecoded advanceRound s).readReg64 .x21 = s.readReg64 .x21 :=
  (decoded_register_frame (fun r => r == 21) advanceRound s (by decide +kernel)).regs 21#5 (by decide)

private theorem savedInput_setPC (s : Arm64.State) (pc : BitVec 64) :
    savedInput (s.setPC pc) = savedInput s := by
  unfold savedInput
  rw [reg_set_pc]
  rfl

private theorem accumulator_setPC (s : Arm64.State) (pc : BitVec 64) :
    accumulator (s.setPC pc) = accumulator s := rfl

structure RoundValue (s out : Arm64.State) (i : Fin 255) : Prop where
  apart : InputApart out
  input : savedInput out = savedInput s
  value : ofLE (accumulator out).bytes =
    let squared := reduceProduct (ofLE (accumulator s).bytes * ofLE (accumulator s).bytes)
    if exponent.testBit i.val then reduceProduct (squared * ofLE (savedInput s).bytes) else squared

private theorem retained_value (s : Arm64.State) (access : RetainAccess s)
    (apart : InputApart s) :
    let out := runDecoded retainSquare s
    InputApart out ∧ savedInput out = savedInput s ∧ accumulator out = squareWords s := by
  have effect := retain_effect s access
  have frame : RegisterFrame nativeSaved s (runDecoded retainSquare s) :=
    decoded_register_frame _ _ _ (by decide +kernel)
  have pointer := frame.regs 21#5 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [InputApart, effect.2.1, pointer]
    exact apart
  · rw [savedInput, pointer, effect.1, storeWords_eq]
    apply readWords_of_cells
    intro n hn
    exact writeWords_outside _ _ _ _ _ (apart n hn).2.2
  · unfold accumulator squareWords
    have mem : (runDecoded retainSquare s).mem =
        Crypto.X25519.Add.ARM64.storeWords s.mem (s.sp + 32#64) (readWords s.mem s.sp) := effect.1
    rw [effect.2.1, mem, read_store]

private theorem inputApart_transport {s out : Arm64.State} (sp : out.sp = s.sp)
    (ptr : out.readReg64 .x21 = s.readReg64 .x21) (apart : InputApart s) : InputApart out := by
  unfold InputApart
  rwa [sp, ptr]

private theorem inputApart_setPC (s : Arm64.State) (p : BitVec 64) (apart : InputApart s) :
    InputApart (s.setPC p) :=
  inputApart_transport (s := s) (out := s.setPC p) rfl (reg_set_pc s p _) apart

private theorem accumulator_at_stack (s out : Arm64.State) (sp : out.sp = s.sp) :
    accumulator out = readWords out.mem (s.sp + 32#64) := by
  unfold accumulator
  rw [sp]

private theorem multiplied_value (a : Arm64.State) (p : BitVec 64)
    (sp : (productCall .multiply a).sp = a.sp)
    (effect : Crypto.X25519.Mul.Standard.ARM64.SerialResult (CallSite.multiply.callee a) (productCall .multiply a))
    (apart : InputApart a) :
    let out := (productCall .multiply a).setPC p
    InputApart out ∧ savedInput out = savedInput a ∧
      ofLE (accumulator out).bytes = reduceProduct (ofLE (squareWords a).bytes * ofLE (savedInput a).bytes) := by
  let worked := productCall .multiply a
  have ptr : worked.readReg64 .x21 = a.readReg64 .x21 := CallSite.multiply.keeps_x21 a
  have moved : InputApart worked := inputApart_transport (s := a) (out := worked) sp ptr apart
  have preserved : savedInput worked = savedInput a := CallSite.multiply.keeps_input a effect apart
  have exactWord : ofLE (readWords worked.mem (a.sp + 32#64)).bytes =
      reduceProduct (ofLE (squareWords a).bytes * ofLE (savedInput a).bytes) :=
    CallSite.multiply.output_value a worked effect
  change InputApart (worked.setPC p) ∧ savedInput (worked.setPC p) = savedInput a ∧ _
  exact ⟨inputApart_setPC worked p moved, (savedInput_setPC worked p).trans preserved,
    (congrArg (fun w : Words => ofLE w.bytes) ((accumulator_setPC worked p).trans
      (accumulator_at_stack a worked sp))).trans exactWord⟩

private theorem RoundValue.advance {s after : Arm64.State} {i : Fin 255}
    (stage : RoundValue s after i) : RoundValue s (runDecoded advanceRound after) i := by
  obtain ⟨parts, same, exactValue⟩ := stage
  have latch := latch_stack after
  have pointer := latch_keeps_pointer after
  refine ⟨?_, ?_, ?_⟩
  · unfold InputApart at parts ⊢
    change ∀ n < 32, OutsideBody (runDecoded advanceRound after).sp
      ((runDecoded advanceRound after).readReg64 .x21 + BitVec.ofNat 64 n)
    rwa [latch.1, pointer]
  · unfold savedInput
    change readWords (runDecoded advanceRound after).mem ((runDecoded advanceRound after).readReg64 .x21) = _
    rw [latch.2, pointer]
    exact same
  · unfold accumulator
    change ofLE (readWords (runDecoded advanceRound after).mem ((runDecoded advanceRound after).sp + 32#64)).bytes = _
    rw [latch.1, latch.2]
    exact exactValue


set_option maxRecDepth 32768 in
set_option maxHeartbeats 1800000 in
theorem round_product {base : BitVec 64} (s : Arm64.State) (i : Fin 255)
    (pc : s.pc = base + 0x38#64) (index : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : RoundResources s i) (apart : InputApart s) :
    RoundValue s (runRound s i) i := by
  let a := afterSquare s
  let sq := productCall .square s
  obtain ⟨⟨_, square⟩, serial, _, squarePC, sqSP, _, counter⟩ :=
    CallSite.square.runMultiply pc loaded mulLoaded live resources.square
  change sq.sp = s.sp at sqSP
  have first : ofLE (squareWords sq).bytes =
      reduceProduct (ofLE (accumulator s).bytes * ofLE (accumulator s).bytes) := by
    unfold squareWords
    rw [sqSP]
    exact CallSite.square.output_value s sq serial
  have atTable : sq.pc = base + 0x48#64 := by
    rw [show sq.pc = _ from squarePC, BitVec.add_assoc]
    rfl
  have table := table_stack sq i.isLt (counter.trans index) resources.tableRead resources.tableWord
  change a.sp = sq.sp ∧ a.mem = sq.mem at table
  have aSP : a.sp = s.sp := table.1.trans sqSP
  have aPtr : a.readReg64 .x21 = s.readReg64 .x21 :=
    (table_saved_reg sq 21#5 (by decide) (by decide)).trans (CallSite.square.keeps_x21 s)
  have aValue : squareWords a = squareWords sq := by
    unfold squareWords
    rw [table.1, table.2]
  have aInput : savedInput a = savedInput s := by
    have same : savedInput a = savedInput sq := by
      unfold savedInput
      have reg : a.readReg64 .x21 = sq.readReg64 .x21 :=
        table_saved_reg sq 21#5 (by decide) (by decide)
      rw [table.2, reg]
    exact same.trans (CallSite.square.keeps_input s serial apart)
  have aApart : InputApart a := by
    unfold InputApart
    rw [aSP, aPtr]
    exact apart
  let after := afterProducts s i
  have stage : RoundValue s after i := by
    cases bit : exponent.testBit i.val
    · have endState : after = runDecoded retainSquare a := by
        simp only [after, afterProducts, bit, Bool.false_eq_true, if_false, a]
      obtain ⟨retained, src, value⟩ := retained_value a (resources.retain bit) aApart
      rw [endState]
      exact ⟨retained, src.trans aInput, by
        simp only [bit, Bool.false_eq_true, if_false]
        rw [value, aValue, first]⟩
    · have endState : after = (productCall .multiply a).setPC ((productCall .multiply a).pc + 20) := by
        simp only [after, afterProducts, bit, if_true, a]
        rfl
      obtain ⟨⟨_, test⟩, branch⟩ := table_replay _ i.isLt atTable (counter.trans index)
        (square.keeps_code loaded) square.final_running resources.tableRead resources.tableWord
      have atCall : a.pc = base + 0x5c#64 := by simpa only [bit, if_true] using branch
      have combined := square.append test
      obtain ⟨_, effect, _, _, sp, _, _⟩ := CallSite.multiply.runMultiply atCall
        (combined.keeps_code loaded) (combined.keeps_code mulLoaded) combined.final_running
        (resources.multiply bit)
      change (productCall .multiply a).sp = a.sp at sp
      obtain ⟨preserved, src, value⟩ := multiplied_value a _ sp effect aApart
      rw [endState]
      exact ⟨preserved, src.trans aInput, by
        simp only [bit, if_true]
        rw [value, aValue, aInput, first]⟩
  exact stage.advance

end Crypto.X25519.Invert.ARM64
