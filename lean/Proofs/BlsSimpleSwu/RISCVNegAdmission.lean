import Proofs.BlsSimpleSwu.RISCVWrite
import Proofs.BlsFp2NegStandard.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFp2NegStandard.RISCV64 (left destination constants stack calleeAddr Boundary Placed Permissions)

inductive Negation where
  | constantB | rootY

def Negation.site : Negation → CallSite
  | .constantB => .negB
  | .rootY => .negY

def Negation.source : Negation → Operand
  | .constantB => .coeff 1
  | .rootY => .work 6

def outputY (s : CPU) := regionSlice (output s) 96 96

def Negation.dest (op : Negation) (origin : CPU) : Region :=
  match op with
  | .constantB => (Operand.work 4).region (layout origin)
  | .rootY => outputY origin

variable {base : Addr} {origin s : CPU} {op : Negation}

theorem output_y_inside (c : Invocation base) {p : Addr} (h : (outputY c.cpu).Contains p) :
    (output c.cpu).Contains p :=
  regionSlice_inside _ 96 96 c.outputWindow.extent (by change 192 ≤ 192; decide) p h

structure NegReady (base : Addr) (origin current : CPU) (op : Negation) : Prop where
  cursor : Cursor base origin current op.site.start
  context : Context origin current
  canonical : BlsFp6Mul.reduced (read (layout origin) current.mem op.source)

structure NegGeometry (origin e : CPU) (op : Negation) : Prop where
  src : left e = op.source.region (layout origin)
  dst : destination e = op.dest origin
  scratch : stack e = childArea origin 112
  addr : e.pc = negAt origin.pc

theorem neg_geometry (c : Invocation base) (h : NegReady base c.cpu s op) :
    NegGeometry c.cpu (entered op.site base s) op := by
  have a := entered_effect op.site base s
  constructor
  · rw [left, a.first]
    cases op
    · exact congrArg (fun p => Region.mk (p + 96#64) 96) h.cursor.table
    · exact congrArg (fun p => Region.mk (p + 576#64) 96) h.cursor.stack
  · rw [destination, a.second]
    cases op
    · exact congrArg (fun p => Region.mk (p + 384#64) 96) h.cursor.stack
    · exact congrArg (fun p => Region.mk (p + 96#64) 96) h.cursor.outputPointer
  · change Region.mk ((entered op.site base s).reg 2#5 - 112#64) 112 = _
    rw [a.stack, h.cursor.stack, ← child_base c.cpu 112 (by decide)]
    rfl
  · rw [a.pc,c.pc]; cases op <;> rfl

theorem neg_destination (c : Invocation base) (op : Negation) :
    (op.dest c.cpu).Valid ∧ (childArea c.cpu 112).Disjoint (op.dest c.cpu) ∧
    (op.dest c.cpu).Disjoint (op.source.region (layout c.cpu)) ∧
    (∀ p, (op.dest c.cpu).Contains p → (scope c.cpu).exclusive p) := by
  have v := layout_valid c.toResources
  cases op
  · exact ⟨Operand.valid v (.work 4),child_apart c 112 (by decide) (.work 4),
      Operand.distinct v (i := 4) (a := .coeff 1) (by decide),
      fun _ hit => .inr (slot_inside c 4 hit)⟩
  · refine ⟨regionSlice_valid _ 96 96 c.outputWindow.extent (by change 192 ≤ 192; decide),
      ?_,?_,fun _ hit => .inl (output_y_inside c hit)⟩
    · exact fun p hit => c.stackOutput p ⟨child_frame c 112 (by decide) hit.1,output_y_inside c hit.2⟩
    · exact fun p hit => c.stackOutput p ⟨slot_inside c 6 hit.2,output_y_inside c hit.1⟩

theorem neg_write_window (c : Invocation base) (ctx : Context c.cpu s) (op : Negation) :
    BlsFp2NegStandard.RISCV64.WriteWindow (op.dest c.cpu) s.mem := by
  cases op
  · exact target_window c ctx 4
  · intro off aligned fit
    have y : (outputY c.cpu).base.toNat % 8 = 0 := by
      have := c.outputWindow.aligned
      change ((output c.cpu).base + BitVec.ofNat 64 96).toNat % 8 = 0
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    exact write_region _ _ (neg_destination c .rootY).1
      (fun p hit => ctx.write p _ (c.writeOutput p (output_y_inside c hit))) _ _ fit y aligned

theorem neg_images {e : CPU} (g : NegGeometry origin e op)
    (i : BlsFp2NegStandard.RISCV64.Image) :
    i.addr e = (Image.negate i).address origin := by
  cases i <;> simp only [BlsFp2NegStandard.RISCV64.Image.addr,calleeAddr,g.addr] <;> rfl

theorem neg_ready (c : Invocation base) (h : NegReady base c.cpu s op) :
    let e := entered op.site base s
    Boundary e ∧ Placed e e ∧ Permissions e e := by
  let e := entered op.site base s
  have ctx := entered_context (base := base) (c := c) op.site h.context
  have g := neg_geometry c h
  have tab : constants e = literalArea c.cpu .negModulus := by
    rw [constants,calleeAddr,show e.pc = _ from g.addr]
    rfl
  have call := entered_effect op.site base s
  have dest := neg_destination c op
  have child := child_windows c ctx 112 (by decide) (by decide)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩
  · rw [g.addr]; exact c.alignedCode (.negate .caller)
  · rw [call.link]; exact aligned_return c _
  · rw [g.dst]; exact dest.1
  · rw [g.src]; exact Operand.valid (layout_valid c.toResources) _
  · rw [tab]; exact (c.literals _).extent
  · rw [g.scratch]; exact child_valid c _ (by decide)
  · rw [g.scratch,g.src]; exact child_apart c _ (by decide) _
  · rw [g.scratch,g.dst]; exact dest.2.1
  · rw [g.scratch,tab]; exact frame_literal c _ (fun _ => child_frame c 112 (by decide)) _
  · rw [g.dst,tab]
    exact fun p hit => c.separated p (dest.2.2.2 p hit.1) (.inr (.inr ⟨_,hit.2⟩))
  · rw [g.dst,g.src]; exact dest.2.2.1
  · rw [g.src,call.memory]; exact h.canonical
  · rw [tab]
    exact (Context.literal_words c ctx .negModulus (Nat.le_refl 48)).trans
      (c.constants.directModulus _ (by simp))
  · intro i; rw [neg_images g]; exact ctx.encoded (c := c) (.negate i)
  · intro i; rw [neg_images g]; exact (ctx.placed (c := c) (.negate i)).executable
  · intro i; rw [neg_images g]; exact c.alignedCode (.negate i)
  · rw [g.src]; exact operand_window c ctx _
  · rw [tab]; exact literal_window c ctx _
  · rw [g.dst]; exact neg_write_window c ctx _
  · rw [g.scratch]; exact child.1
  · rw [g.scratch]; exact child.2

#print axioms output_y_inside
#print axioms neg_geometry
#print axioms neg_destination
#print axioms neg_write_window
#print axioms neg_images
#print axioms neg_ready

end Crypto.BlsSimpleSwu.RISCV64
