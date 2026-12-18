import Proofs.BlsSimpleSwu.ARMWrite

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2NegStandard.ARM64 (AmbientInvocation fieldRegion leftAddr resultAddr)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

inductive Negation where
  | constantB | rootY

def Negation.site : Negation → CallSite
  | .constantB => .negB
  | .rootY => .negY

def Negation.source : Negation → Operand
  | .constantB => .coeff 1
  | .rootY => .work 6

def outputY (s : State) := regionSlice (output s) 96 96

def Negation.dest (op : Negation) (base : Address) (origin : State) : Region :=
  match op with
  | .constantB => (Operand.work 4).region (layout base origin)
  | .rootY => outputY origin

variable {base : Address} {origin s : State} {op : Negation}

theorem output_y_inside (c : Invocation base) {p : Address} (h : (outputY c.cpu).Contains p) :
    (output c.cpu).Contains p :=
  regionSlice_inside _ 96 96 c.outputValid (by change 192 ≤ 192; decide) p h

structure NegReady (base : Address) (origin current : State) (op : Negation) : Prop where
  cursor : Cursor base origin current op.site.start
  context : Context base origin current
  canonical : BlsFp6Mul.reduced (read (layout base origin) current.mem op.source)

theorem NegReady.call (h : NegReady base origin s op) :
    LinkedExecution (imageAt base) s (invokeEventsAt op.site base (workingStack origin)) (entered op.site s) ∧
      Context base origin (entered op.site s) := by
  have invoke := invoke_segment op.site h.cursor.pc (h.context.loaded .wrapper) h.cursor.live
  have effect := entered_effect op.site base s h.cursor.pc
  rw [invoke_observations op.site base s h.cursor.pc, h.cursor.stack] at invoke
  exact ⟨invoke, h.context.advance invoke
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) effect.memory)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) effect.memory)⟩

theorem neg_geometry (h : NegReady base origin s op) :
    fieldRegion (leftAddr (entered op.site s)) = op.source.region (layout base origin) ∧
      fieldRegion (resultAddr (entered op.site s)) = op.dest base origin := by
  have e := entered_effect op.site base s h.cursor.pc
  change (⟨(entered op.site s).readReg64 .x0,96⟩ : Region) = _ ∧
    (⟨(entered op.site s).readReg64 .x1,96⟩ : Region) = _
  rw [e.first, e.second]
  cases op <;> simp [Negation.site, Negation.source, Negation.dest, CallSite.first, CallSite.second,
    h.cursor.stack, h.cursor.table, h.cursor.outputPointer, Operand.region, layout, Layout.tableArea,
    Layout.workArea, regionSlice, outputY]

theorem neg_exclusive (c : Invocation base) (op : Negation) {p : Address}
    (m : (op.dest base c.cpu).Contains p) : (scope base c.cpu).exclusive p := by
  cases op
  · exact .inr (slot_inside c 4 m)
  · exact .inl (output_y_inside c m)

def negInvocation (c : Invocation base) (h : NegReady base c.cpu s op) :
    AmbientInvocation (negAt base) := by
  let e := entered op.site s
  have ctx := h.call.2
  have edge := entered_effect op.site base s h.cursor.pc
  have inputEq := (neg_geometry h).1
  have outEq := (neg_geometry h).2
  have src : leftAddr e = op.source.addr (layout base c.cpu) := congrArg Region.base inputEq
  have dst : resultAddr e = (op.dest base c.cpu).base := congrArg Region.base outEq
  refine {
    cpu := e
    pc := ?_
    live := edge.live.trans h.cursor.live
    code := ctx.loaded .negate
    codeExtent := c.validCode .negate
    constantsExtent := c.validLiteral .negModulus
    constantsMatch := (ctx.literal_words c .negModulus (Nat.le_refl 48)).trans
      (c.constants.directModulus .negModulus (by simp))
    leftValid := ?_
    resultExtent := ?_
    leftExtent := ?_
    leftDisjoint := ?_
    codeDisjoint := ?_
    constantsDisjoint := ?_
    alignedResult := ?_
    alignedLeft := ?_
    alignedConstants := c.alignedLiteral .negModulus
    alignedStack := ?_
    alignedReturn := ?_
    readLeft := ?_
    readConstants := fun p a => ctx.read p (c.readLiteral .negModulus p a)
    writeResult := ?_ }
  · rw [edge.pc]; cases op <;> rfl
  · change (readFp2 e.mem (leftAddr e)).canonical
    rw [src, edge.memory]
    exact h.canonical
  · rw [outEq]
    cases op
    · exact Operand.valid (layout_valid c) (.work 4)
    · exact regionSlice_valid _ 96 96 c.outputValid (by change 192 ≤ 192; decide)
  · rw [inputEq]; exact Operand.valid (layout_valid c) _
  · rw [outEq, inputEq]
    cases op
    · exact Operand.distinct (layout_valid c) (i := 4) (a := .coeff 1) (by decide)
    · exact fun p ⟨a,b⟩ => c.stackOutput p ⟨slot_inside c 6 b, output_y_inside c a⟩
  · rw [outEq]
    exact fun p ⟨a,b⟩ => c.separated p (neg_exclusive c op a) (.inr (.inl ⟨.negate,b⟩))
  · rw [outEq]
    exact fun p ⟨a,b⟩ => c.separated p (neg_exclusive c op a) (.inr (.inr ⟨.negModulus,b⟩))
  · rw [dst]
    cases op
    · exact operand_aligned c (.work 4)
    · change ((output c.cpu).base + 96#64).toNat % 8 = 0
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, c.alignedOutput]
      rfl
  · rw [src]; exact operand_aligned c _
  · change ((entered op.site s).sp &&& 15#64 == 0#64) = true
    rw [edge.stack, h.cursor.stack, working_aligned c]
    rfl
  · rw [show e.readReg64 .lr = _ from edge.link]
    exact child_return_aligned c op.site
  · rw [inputEq]; exact operand_read c ctx _
  · rw [outEq]
    intro p m
    apply ctx.write
    cases op
    · exact c.writeFrame p (slot_inside c 4 m)
    · exact c.writeOutput p (output_y_inside c m)

#print axioms output_y_inside
#print axioms NegReady.call
#print axioms neg_geometry
#print axioms neg_exclusive

end Crypto.BlsSimpleSwu.ARM64
