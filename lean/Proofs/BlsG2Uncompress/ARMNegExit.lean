import Proofs.BlsG2Uncompress.ARMNegBody

set_option maxRecDepth 22000
set_option maxHeartbeats 850000

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG2Double (readPoint)
open Crypto.BlsFp2NegStandard.ARM64 (leftAddr resultAddr fieldRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem)

variable {base : Address} {s t : State} {x : Element} {y : Nat × Nat}

structure ReadyReturn (base : Address) (origin current : State) (value : BlsG2Neg.Point) : Prop where
  cursor : Cursor base origin current ExitLane.success.offset
  context : Context base origin current
  saved : ∀ p, (saveArea origin).Contains p → current.mem.cells p = (frameMem origin 96#64).cells p
  frame : ∀ p, ¬(frame origin).Contains p → ¬(output origin).Contains p → current.mem.cells p = origin.mem.cells p
  point : readPoint current.mem (output origin).base = value

def inverted (x : Element) (y : Nat × Nat) : BlsG2Neg.Point :=
  ⟨x, packed (BlsFp2NegStandard.reference (packed y)), one⟩

theorem update_y (c : Invocation base) (h : Published base c.cpu s x y 0x2c0)
    (keep : ∀ p, ¬(outputY c.cpu).Contains p → t.mem.cells p = s.mem.cells p)
    (value : (readFp2 t.mem (outputY c.cpu).base).bytes = packed (BlsFp2NegStandard.reference (packed y))) :
    readPoint t.mem (output c.cpu).base = inverted x y := by
  have low : readFp2 t.mem (regionSlice (output c.cpu) 0 96).base =
      readFp2 s.mem (regionSlice (output c.cpu) 0 96).base := by
    apply read_pair_same (regionSlice_valid _ 0 96 c.outputValid (by change 96 ≤ 288; decide))
    intro p inside
    exact keep p (fun a => regionSlices_disjoint _ 0 96 96 96 c.outputValid (by decide)
      (by change 192 ≤ 288; decide) p ⟨inside,a⟩)
  simp only [regionSlice, BitVec.add_zero] at low
  have high : readFp2 t.mem ((output c.cpu).base + 192#64) = readFp2 s.mem ((output c.cpu).base + 192#64) := by
    apply read_pair_same (regionSlice_valid _ 192 96 c.outputValid (Nat.le_refl 288))
    intro p inside
    exact keep p (fun a => regionSlices_disjoint _ 96 96 192 96 c.outputValid (by decide)
      (Nat.le_refl 288) p ⟨a,inside⟩)
  rw [readPoint, low, high]
  have previous := h.point
  simp only [readPoint, BlsG2Neg.Point.mk.injEq] at previous
  change (readFp2 t.mem ((output c.cpu).base + 96#64)).bytes = _ at value
  rw [previous.1, previous.2.2, value]
  rfl

theorem neg_exit (c : Invocation base) (h : Published base c.cpu s x y 0x2c0)
    {ev : List InstructionObservation} (path : LinkedExecution (imageAt base) (entered .negate s) ev t)
    (res : Neg.Outcome (negInvocation c h) t) :
    ReadyReturn base c.cpu t (inverted x y) := by
  have edge := entered_effect .negate base s h.cursor.pc
  have same : (negInvocation c h).cpu = entered .negate s := rfl
  have dst : resultAddr (negInvocation c h).cpu = (outputY c.cpu).base := (neg_addresses h).2
  have kept (p : Address) (away : ¬(outputY c.cpu).Contains p) : t.mem.cells p = s.mem.cells p := by
    rw [res.frame, same, edge.memory]
    rw [dst]
    exact away
  have ctx := h.invoke.2.advance path
    (fun p a => res.frame p (by rw [dst]; exact fun hit => c.separated p (.inl (output_y_inside c hit)) (.inl a)))
    (fun p ⟨k,a⟩ => res.frame p (by rw [dst]; exact fun hit => c.separated p (.inl (output_y_inside c hit)) (.inr (.inr ⟨k,a⟩))))
  refine ⟨⟨res.ret.trans edge.link, res.stack.trans (edge.stack.trans h.cursor.stack),
    (res.saved.regs 19 (by decide)).trans (edge.input.trans h.cursor.inputPointer),
    (res.saved.regs 20 (by decide)).trans (edge.output.trans h.cursor.outputPointer),
    (res.saved.regs 21 (by decide)).trans (edge.header.trans h.cursor.header), res.running⟩, ctx, ?_, ?_, ?_⟩
  · intro p saved
    exact (kept p (fun a => c.stackOutput p ⟨local_inside c 1728 96 (by decide) saved,
      output_y_inside c a⟩)).trans (h.saved p saved)
  · intro p outside away
    exact (kept p (fun a => away (output_y_inside c a))).trans (h.frame p outside away)
  · apply update_y c h kept
    have v := res.value
    rw [dst, same, neg_input h] at v
    exact v

#print axioms update_y
#print axioms neg_exit

end Crypto.BlsG2Uncompress.ARM64
