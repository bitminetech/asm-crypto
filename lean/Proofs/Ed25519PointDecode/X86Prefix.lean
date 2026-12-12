import Proofs.Ed25519PointDecode.X86ExecuteStage
import Proofs.Ed25519PointDecode.RISCV64RootFinish

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.Ed25519.PointAdd.X86_64 (memoryWordsAgrees)
open Crypto.Ed25519.PointEncode.ARM64 (slice_valid disjointSlices)

theorem StageExecution.keepsSlot {base : Val} {c : Caller base} {s t : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (ran : StageExecution c s t i k events)
    (x : Slot) (valid : x.Valid) (read : x.Readable = true) (apart : x ≠ destinationSlot i) :
    slotValue c t x = slotValue c s x := by
  unfold slotValue fieldAt
  apply congrArg Crypto.X25519.Add.Words.bytes
  apply memoryWordsAgrees _ _ _ ((x.field c).symm ▸ x.extent c valid)
  intro p hit
  have found : (x.area c).Contains p := x.field c ▸ hit
  have h := validSlots i k
  exact ran.frame p
    (fun w => Slot.apart c h.2.2.1 valid h.2.2.2.2.2.1 read apart.symm p ⟨w, found⟩)
    (fun w => Slot.workApart c valid (by decide : 0 + 240 ≤ 240) (by decide) p ⟨w, found⟩)

def prefixCursor (n : Nat) (fit : n < 18) : Fin fieldStages.size := ⟨n, Nat.lt_trans fit (by decide)⟩

def prefixPC (n : Nat) : Nat :=
  if h : n < 18 then (stageAt (prefixCursor n h)).startPC else 614

set_option maxRecDepth 16000 in
theorem prefixResume : ∀ i : Fin 18, (stageAt (prefixCursor i i.isLt)).callPC + 5 = prefixPC (i + 1) := by
  decide +kernel

def storeField (values : Slot → PointEncode.Encoding) (i : Fin fieldStages.size) : Slot → PointEncode.Encoding :=
  fun x => if x = destinationSlot i then
    (stageAt i).operation.value (values (leftSlot i false)) (values (rightSlot i))
  else values x

def prefixValues (start : Slot → PointEncode.Encoding) : Nat → Slot → PointEncode.Encoding
  | 0 => start
  | n + 1 => if h : n < 18 then storeField (prefixValues start n) (prefixCursor n h) else prefixValues start n

def literalValue (offset : Nat) : PointEncode.Encoding :=
  if offset = coefficientOffset then RISCV64.fieldOperations.d
  else if offset = exponentOffset then RISCV64.fieldOperations.exponent
  else RISCV64.fieldOperations.sqrtMinusOne

def prefixInitial (y : PointEncode.Encoding) : Slot → PointEncode.Encoding
  | .local 0 => y
  | .local 320 => PointDecode.one
  | .literal off => literalValue off
  | _ => PointDecode.zero

set_option maxRecDepth 16000 in
private theorem literalBound : EthLib.Base.ByteOrder.ofLE (literalValue exponentOffset) < 2^255 := by
  decide +kernel

theorem prefixDestLocal : ∀ j : Fin 18, ∃ off : Fin 352,
    destinationSlot (prefixCursor j j.isLt) = .local off.val := by
  intro j
  fin_cases j
  · exact ⟨⟨32, by decide⟩, rfl⟩
  · exact ⟨⟨96, by decide⟩, rfl⟩
  · exact ⟨⟨64, by decide⟩, rfl⟩
  · exact ⟨⟨96, by decide⟩, rfl⟩
  · exact ⟨⟨32, by decide⟩, rfl⟩
  · exact ⟨⟨128, by decide⟩, rfl⟩
  · exact ⟨⟨32, by decide⟩, rfl⟩
  · exact ⟨⟨256, by decide⟩, rfl⟩
  · exact ⟨⟨192, by decide⟩, rfl⟩
  · exact ⟨⟨256, by decide⟩, rfl⟩
  · exact ⟨⟨160, by decide⟩, rfl⟩
  · exact ⟨⟨32, by decide⟩, rfl⟩
  · exact ⟨⟨224, by decide⟩, rfl⟩
  · exact ⟨⟨256, by decide⟩, rfl⟩
  · exact ⟨⟨224, by decide⟩, rfl⟩
  · exact ⟨⟨128, by decide⟩, rfl⟩
  · exact ⟨⟨256, by decide⟩, rfl⟩
  · exact ⟨⟨192, by decide⟩, rfl⟩

theorem prefixLiteral (start : Slot → PointEncode.Encoding) (n off : Nat) :
    prefixValues start n (.literal off) = start (.literal off) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases fit : n < 18
    · rw [prefixValues, dif_pos fit]
      obtain ⟨j, dst⟩ := prefixDestLocal ⟨n, fit⟩
      simp only [storeField, dst, reduceCtorEq, if_false, ih]
    · rw [prefixValues, dif_neg fit, ih]

structure PrefixState {base : Val} (c : Caller base) (s : Cpu) (initial : Slot → PointEncode.Encoding)
    (n : Nat) : Prop where
  placement : Placement base c s
  pc : s.rip = base + BitVec.ofNat 64 (prefixPC n)
  values : ∀ x : Slot, x.Valid → x.Readable = true → slotValue c s x = prefixValues initial n x

theorem PrefixState.runStage {base : Val} {c : Caller base} {s : Cpu}
    {start : Slot → PointEncode.Encoding} {n : Nat}
    (st : PrefixState c s start n) (fit : n < 18)
    (literal : start (.literal exponentOffset) = literalValue exponentOffset) :
    ∃ out events, StageExecution c s out (prefixCursor n fit) false events ∧
      PrefixState c out start (n + 1) := by
  let i := prefixCursor n fit
  have pc := st.pc
  rw [prefixPC, dif_pos fit] at pc
  have off : (Slot.literal exponentOffset).Valid := by decide
  have exponent := st.values (.literal exponentOffset) off rfl
  rw [prefixLiteral] at exponent
  have bounded : EthLib.Base.ByteOrder.ofLE (slotValue c s (.literal exponentOffset)) < 2^255 := by
    rw [exponent, literal]
    exact literalBound
  obtain ⟨out, events, step⟩ := executeStage i st.placement pc false (by intro impossible; change n = 19 at impossible; omega) bounded
  refine ⟨out, events, step, ⟨step.placement, ?_, ?_⟩⟩
  · exact step.pc.trans (congrArg (fun off => base + BitVec.ofNat 64 off) (prefixResume ⟨n, fit⟩))
  · intro x valid read
    rw [prefixValues, dif_pos fit]
    by_cases same : x = destinationSlot i
    · subst x
      rw [step.value]
      unfold StageValue storeField
      rw [if_pos rfl, st.values _ (validSlots i false).1 (validSlots i false).2.2.2.1,
        st.values _ (validSlots i false).2.1 (validSlots i false).2.2.2.2.1]
    · rw [step.keepsSlot x valid read same, st.values x valid read, storeField, if_neg same]

inductive PrefixTrace {base : Val} (c : Caller base) :
    Nat → Cpu → List Event → Prop where
  | start (s : Cpu) : PrefixTrace c 0 s []
  | next {n : Nat} {s out : Cpu} {a b : List Event} (fit : n < 18)
      (before : PrefixTrace c n s a)
      (pc : s.rip = base + BitVec.ofNat 64 (stageAt (prefixCursor n fit)).startPC)
      (exponent : slotValue c s (.literal exponentOffset) = literalValue exponentOffset)
      (stage : StageExecution c s out (prefixCursor n fit) false b) :
      PrefixTrace c (n + 1) out (a ++ b)

theorem PrefixTrace.paired {base : Val} {c d : Caller base} {s t : Cpu} {n : Nat}
    {a b : List Event} (one : PrefixTrace c n s a) (other : PrefixTrace d n t b)
    (sp : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (output : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi) : a = b := by
  induction one generalizing t b with
  | start => cases other; rfl
  | next fit left pc exponent stage ih =>
    cases other with
    | next fit' right pc' exponent' stage' =>
      rw [ih right, stage.paired stage' pc pc' sp output (fun _ => exponent.trans exponent'.symm)]

structure PrefixExecution {base : Val} (c : Caller base) (s out : Cpu)
    (events : List Event) (start : Slot → PointEncode.Encoding) (n : Nat) : Prop where
  path : NativePath base c.clipped s events out
  trace : PrefixTrace c n out events
  bound : events.length ≤ n * (childInstructionBound + 8)
  state : PrefixState c out start n
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  frame : ∀ p, ¬(workSlice c 0 592).Contains p → out.mem.read p = s.mem.read p

theorem runPrefix {base : Val} {c : Caller base} {s : Cpu} {start : Slot → PointEncode.Encoding}
    (initial : PrefixState c s start 0) (n : Nat) (bound : n ≤ 18)
    (literal : start (.literal exponentOffset) = literalValue exponentOffset) :
    ∃ out events, PrefixExecution c s out events start n := by
  induction n with
  | zero => exact ⟨s, [], ⟨.nil _, .start _, by simp, initial, fun _ => rfl, fun _ _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨mid, a, pre⟩ := ih (by omega)
    have fit : n < 18 := by omega
    obtain ⟨out, b, stage, next⟩ := pre.state.runStage fit literal
    have pc := pre.state.pc
    rw [prefixPC, dif_pos fit] at pc
    have exp := pre.state.values (.literal exponentOffset) (by decide) rfl
    rw [prefixLiteral, literal] at exp
    refine ⟨out, a ++ b, ⟨pre.path.append stage.path, .next fit pre.trace pc exp stage, ?_, next, fun i => (stage.saved i).trans (pre.saved i), ?_⟩⟩
    · rw [List.length_append, Nat.succ_mul]
      exact Nat.add_le_add pre.bound stage.bound
    · intro p outside
      have work : (workSlice c 0 592).Valid := slice_valid c.storageValid (by decide : 0 + 592 ≤ 648) (by decide)
      refine (stage.frame p ?_ ?_).trans (pre.frame p outside)
      · obtain ⟨off, localSlot⟩ := prefixDestLocal ⟨n, by omega⟩
        rw [localSlot]
        intro there
        have slotValid : (Slot.local off.val).Valid := by rw [← localSlot]; exact (validSlots _ false).2.2.1
        have fits : 240 + off.val + 32 ≤ 592 := by
          have : off.val % 32 = 0 ∧ off.val + 32 ≤ 352 := slotValid
          omega
        refine outside (Crypto.Ed25519.PointEncode.ARM64.slice_inside work fits (by decide) p ?_)
        simpa [workSlice, Slot.area, Crypto.Ed25519.PointEncode.ARM64.slice] using there
      · intro there
        refine outside (Crypto.Ed25519.PointEncode.ARM64.slice_inside work
          (by decide : 0 + 240 ≤ 592) (by decide) p ?_)
        simpa [workSlice, Crypto.Ed25519.PointEncode.ARM64.slice] using there

open PointEncode (Encoding)

structure CandidateValues {base : Val} (c : Caller base) (s : Cpu) (y : Encoding) : Prop where
  yBytes : slotValue c s (.local 0) = y
  zero : slotValue c s (.local 288) = PointDecode.zero
  one : slotValue c s (.local 320) = PointDecode.one
  root : slotValue c s (.local 32) = (candidateCalls y).root
  v : slotValue c s (.local 64) = (candidateCalls y).v
  u : slotValue c s (.local 96) = (candidateCalls y).u
  test : slotValue c s (.local 224) = RISCV64.testValue y
  positive : slotValue c s (.local 128) = RISCV64.positiveValue y
  negative : slotValue c s (.local 192) = RISCV64.negativeValue y

private inductive Expr
  | datum (slot : Slot)
  | binary (op : FieldOperation) (a b : Expr)
  | canonical (a : Expr)
  deriving DecidableEq

private def Expr.eval (values : Slot → Encoding) : Expr → Encoding
  | .datum x => values x
  | .binary op a b => op.value (a.eval values) (b.eval values)
  | .canonical a => PointDecode.freeze (a.eval values)

private def Expr.field (op : FieldOperation) (a b : Expr) : Expr :=
  if op = .freeze then .canonical a else .binary op a b

private theorem Expr.fieldEval (op : FieldOperation) (a b : Expr) (values : Slot → Encoding) :
    (Expr.field op a b).eval values = op.value (a.eval values) (b.eval values) := by
  cases op <;> rfl

private def exprPrefix : Nat → Slot → Expr
  | 0 => .datum
  | n + 1 => if h : n < 18 then
    let i := prefixCursor n h
    fun x => if x = destinationSlot i then Expr.field (stageAt i).operation
      (exprPrefix n (leftSlot i false)) (exprPrefix n (rightSlot i))
    else exprPrefix n x
    else exprPrefix n

private theorem exprPrefix_eval (values : Slot → Encoding) (n : Nat) (x : Slot) :
    (exprPrefix n x).eval values = prefixValues values n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    unfold exprPrefix prefixValues
    split
    · rename_i h
      unfold storeField
      dsimp only
      split
      · rename_i hit
        rw [Expr.fieldEval, ih, ih]
      · rename_i miss
        exact ih x
    · rename_i h
      exact ih x

private def exprU : Expr :=
  let y := Expr.datum (.local 0)
  .binary .sub (.binary .mul y y) (.datum (.local 320))

private def exprV : Expr :=
  let y := Expr.datum (.local 0)
  .binary .add (.binary .mul (.binary .mul y y) (.datum (.literal coefficientOffset))) (.datum (.local 320))

private def exprRoot : Expr :=
  let v := exprV
  let v3 := Expr.binary .mul (.binary .mul v v) v
  let v7 := Expr.binary .mul (.binary .mul v3 v3) v
  .binary .mul (.binary .mul exprU v3)
    (.binary .pow (.binary .mul exprU v7) (.datum (.literal exponentOffset)))

set_option maxRecDepth 16000 in
private theorem candidateExpr :
    exprPrefix 18 (.local 0) = .datum (.local 0) ∧
    exprPrefix 18 (.local 288) = .datum (.local 288) ∧
    exprPrefix 18 (.local 320) = .datum (.local 320) ∧
    exprPrefix 18 (.local 32) = exprRoot ∧ exprPrefix 18 (.local 64) = exprV ∧
    exprPrefix 18 (.local 96) = exprU ∧
    exprPrefix 18 (.local 224) = .canonical (.binary .mul (.binary .mul exprRoot exprRoot) exprV) ∧
    exprPrefix 18 (.local 128) = .canonical exprU ∧
    exprPrefix 18 (.local 192) = .canonical (.binary .sub (.datum (.local 288)) (.canonical exprU)) := by
  decide +kernel

private def Expr.Source : Expr → (Slot → Prop) → Prop
  | .datum x, allowed => allowed x
  | .binary _ a b, allowed => a.Source allowed ∧ b.Source allowed
  | .canonical a, allowed => a.Source allowed

private theorem Expr.eval_agrees {a : Expr} {f g : Slot → Encoding} {allowed : Slot → Prop}
    (proof : a.Source allowed) (same : ∀ x, allowed x → f x = g x) : a.eval f = a.eval g := by
  induction a with
  | datum x => exact same x proof
  | binary op a b ia ib => exact congrArg₂ op.value (ia proof.1) (ib proof.2)
  | canonical a ih => exact congrArg PointDecode.freeze (ih proof)

inductive InitializedSlot : Slot → Prop
  | ordinate : InitializedSlot (.local 0)
  | zero : InitializedSlot (.local 288)
  | one : InitializedSlot (.local 320)
  | literal (off : Nat) (valid : (Slot.literal off).Valid) : InitializedSlot (.literal off)

structure InitialValues (start : Slot → Encoding) (y : Encoding) : Prop where
  holds : ∀ x, InitializedSlot x → start x = prefixInitial y x

private theorem knownU : exprU.Source InitializedSlot :=
  ⟨⟨.ordinate, .ordinate⟩, .one⟩

private theorem knownV : exprV.Source InitializedSlot :=
  ⟨⟨⟨.ordinate, .ordinate⟩, .literal coefficientOffset (by decide)⟩, .one⟩

private theorem knownRoot : exprRoot.Source InitializedSlot := by
  have v3 : (Expr.binary .mul (.binary .mul exprV exprV) exprV).Source InitializedSlot :=
    ⟨⟨knownV, knownV⟩, knownV⟩
  exact ⟨⟨knownU, v3⟩, ⟨⟨knownU, ⟨⟨v3, v3⟩, knownV⟩⟩, .literal exponentOffset (by decide)⟩⟩

attribute [local irreducible] PointDecode.mul PointDecode.add PointDecode.sub PointDecode.freeze
  Crypto.Ed25519.FePow.foldedReference in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem PrefixState.candidate {base : Val} {c : Caller base} {s : Cpu} {y : Encoding}
    {start : Slot → Encoding} (st : PrefixState c s start 18) (initial : InitialValues start y) :
    CandidateValues c s y := by
  obtain ⟨y', zero, one, root, v, u, test, pos, neg⟩ := candidateExpr
  have transfer (x : Slot) (valid : x.Valid) (read : x.Readable = true) {e : Expr}
      (found : exprPrefix 18 x = e) (admitted : e.Source InitializedSlot) :
      slotValue c s x = e.eval (prefixInitial y) := by
    rw [st.values x valid read, ← exprPrefix_eval, found]
    exact Expr.eval_agrees admitted initial.holds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact transfer (.local 0) (by decide) rfl y' .ordinate
  · exact transfer (.local 288) (by decide) rfl zero .zero
  · exact transfer (.local 320) (by decide) rfl one .one
  · exact transfer (.local 32) (by decide) rfl root knownRoot
  · exact transfer (.local 64) (by decide) rfl v knownV
  · exact transfer (.local 96) (by decide) rfl u knownU
  · exact transfer (.local 224) (by decide) rfl test ⟨⟨knownRoot, knownRoot⟩, knownV⟩
  · exact transfer (.local 128) (by decide) rfl pos knownU
  · exact transfer (.local 192) (by decide) rfl neg ⟨.zero, knownU⟩

end Crypto.Ed25519.PointDecode.X86_64
