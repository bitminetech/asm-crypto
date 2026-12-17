import Proofs.BlsG2Uncompress.RISCVCompared
import Proofs.BlsG2Uncompress.RISCVNegAdmission
import Proofs.BlsG2Uncompress.ARMChild

set_option maxRecDepth 24000
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint regionSlice_inside)
open Crypto.BlsG2Double (readPoint)
open Crypto.BlsG2Neg (Point)
open Crypto.Baseline (Region)
open Crypto.BlsFp2NegStandard.RISCV64 (Boundary Placed Permissions)

variable {x : Element} {y : Nat × Nat}

def outputY (s : CPU) := regionSlice (callerOutput s) 96 96

def inverted (x : Element) (y : Nat × Nat) : Point :=
  ⟨x, packed (BlsFp2NegStandard.reference (packed y)), one⟩

theorem Committed.neg_resources (h : Committed base s a x y)
    (room : NegPlacement (negEntry base (finiteEntry s))) :
    let entry := negEntry base a
    Boundary entry ∧ Placed entry entry ∧ Permissions entry entry := by
  have edge := entered_effect .negate base a
  apply room.resources (h.stable.memory (entered_effect .negate base (finiteEntry s)).memory edge.memory)
    (neg_same base h.anchors.stack h.anchors.output)
  apply coeffs_valid _ h.canonical
  simp only [edge.memory, edge.first, CallSite.first, h.anchors.stack]
  exact h.root

theorem Committed.neg_keeps (h : Committed base s a x y)
    (memory : CallerMemory s) (neg : NegCall (negEntry base a) t)
    (p : Addr) (work : outsideWork (finiteEntry s) p) (away : ¬(outputY s).Contains p) :
    t.mem.cells p = a.mem.cells p := by
  have arg := entered_effect .negate base a
  have dst : (negEntry base a).reg 11#5 = s.reg 11#5 + 96#64 :=
    arg.second.trans (congrArg (· + 96#64) (h.anchors.output.trans (finite_entry_state s).2.2.1))
  have stack : (negEntry base a).reg 2#5 = (finiteEntry s).reg 2#5 := arg.stack.trans h.anchors.stack
  rw [← arg.memory]
  apply neg.outside
  rintro (out | spill)
  · change (Region.mk ((negEntry base a).reg 11#5) 96).Contains p at out
    rw [dst] at out
    exact away out
  · change (Region.mk ((negEntry base a).reg 2#5 - 112#64) 112).Contains p at spill
    rw [stack] at spill
    exact outside_stack (caller_limits memory) work 112 (by decide) spill

theorem Committed.neg_frame (h : Committed base s a x y)
    (memory : CallerMemory s) (neg : NegCall (negEntry base a) t) : CommitFrame s t := by
  have inside : ∀ p, (outputY s).Contains p → (callerOutput s).Contains p :=
    regionSlice_inside _ 96 96 memory.outputValid (by change 192 ≤ 288; decide)
  constructor
  · intro p hit
    exact (h.neg_keeps memory neg p (outside_saved memory (.inr hit))
      (fun hy => memory.stackOutput p ⟨saved_in_caller_stack memory p hit, inside p hy⟩)).trans (h.frame.saved p hit)
  · intro p away dest
    exact (h.neg_keeps memory neg p (outside_saved memory (.inl away))
      (fun hy => dest (inside p hy))).trans (h.frame.outside p away dest)

theorem Committed.neg_point (h : Committed base s a x y)
    (memory : CallerMemory s) (neg : NegCall (negEntry base a) t) :
    readPoint t.mem (s.reg 11#5) = inverted x y := by
  have keep (p : Addr) (hit : (callerOutput s).Contains p) (away : ¬(outputY s).Contains p) :
      t.mem.cells p = a.mem.cells p :=
    h.neg_keeps memory neg p (outside_saved memory (.inl (fun z => memory.stackOutput p ⟨z, hit⟩))) away
  have low : readFp2 t.mem (regionSlice (callerOutput s) 0 96).base =
      readFp2 a.mem (regionSlice (callerOutput s) 0 96).base := by
    apply ARM64.read_pair_same (regionSlice_valid _ 0 96 memory.outputValid (by change 96 ≤ 288; decide))
    intro p inside
    exact keep p (regionSlice_inside _ 0 96 memory.outputValid (by change 96 ≤ 288; decide) p inside)
      (fun v => regionSlices_disjoint _ 0 96 96 96 memory.outputValid (by decide)
        (by change 192 ≤ 288; decide) p ⟨inside,v⟩)
  simp only [regionSlice, callerOutput, BitVec.add_zero] at low
  have high : readFp2 t.mem (s.reg 11#5 + 192#64) = readFp2 a.mem (s.reg 11#5 + 192#64) := by
    apply ARM64.read_pair_same (regionSlice_valid _ 192 96 memory.outputValid (Nat.le_refl 288))
    intro p inside
    exact keep p (regionSlice_inside _ 192 96 memory.outputValid (Nat.le_refl 288) p inside)
      (fun v => regionSlices_disjoint _ 96 96 192 96 memory.outputValid (by decide)
        (Nat.le_refl 288) p ⟨v,inside⟩)
  have arg := entered_effect .negate base a
  have dst : (negEntry base a).reg 11#5 = s.reg 11#5 + 96#64 :=
    arg.second.trans (congrArg (· + 96#64) (h.anchors.output.trans (finite_entry_state s).2.2.1))
  have src : (negEntry base a).reg 10#5 = (finiteEntry s).reg 2#5 + 96#64 :=
    arg.first.trans (congrArg (· + 96#64) h.anchors.stack)
  have value := neg.value
  rw [dst, src, show (negEntry base a).mem = a.mem from arg.memory, h.root] at value
  have previous := h.point
  simp only [readPoint, Point.mk.injEq] at previous
  rw [readPoint, low, high, previous.1, previous.2.2, value]
  rfl

#print axioms Committed.neg_resources
#print axioms Committed.neg_keeps
#print axioms Committed.neg_frame
#print axioms Committed.neg_point

end Crypto.BlsG2Uncompress.RISCV64
