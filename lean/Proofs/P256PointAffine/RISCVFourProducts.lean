import Proofs.P256PointAffine.RISCVProductResources

namespace Crypto.P256.PointAffine.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModMul (referenceValue)

set_option maxRecDepth 18500
set_option maxHeartbeats 8500000

attribute [local irreducible] performed

theorem Registers.trans {s t u : CPU} (one : Registers s t) (two : Registers t u) : Registers s u :=
  ⟨two.stack.trans one.stack, two.input.trans one.input, two.output.trans one.output, two.table.trans one.table⟩

structure ProductGeometry (s : CPU) : Prop where
  leftY : (slotRegion s .outputX).Disjoint (slotRegion s .y)
  leftInv : (slotRegion s .outputX).Disjoint (slotRegion s .inverse)
  leftOne : (slotRegion s .outputX).Disjoint (slotRegion s .rawOne)
  rightOne : (slotRegion s .outputY).Disjoint (slotRegion s .rawOne)
  rightLeft : (slotRegion s .outputY).Disjoint (slotRegion s .outputX)

def afterProducts (s : CPU) : CPU := performed 3 (performed 2 (performed 1 (performed 0 s)))

def allProductEvents (s : CPU) : List (List Access) :=
  let s1 := performed 0 s
  let s2 := performed 1 s1
  let s3 := performed 2 s2
  ((productEvents 0 s ++ productEvents 1 s1) ++ productEvents 2 s2) ++ productEvents 3 s3

structure ProductControls (base : Addr) (s : CPU) : Prop where
  r0 : ProductResult base 0 s (performed 0 s)
  r1 : ProductResult base 1 (performed 0 s) (performed 1 (performed 0 s))
  r2 : ProductResult base 2 (performed 1 (performed 0 s)) (performed 2 (performed 1 (performed 0 s)))
  r3 : ProductResult base 3 (performed 2 (performed 1 (performed 0 s))) (afterProducts s)

structure ProductsComplete (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + 126#64
  frame : Registers s t
  x : value t .outputX = referenceValue prime (referenceValue prime (value s .x) (value s .inverse)) 1
  y : value t .outputY = referenceValue prime (referenceValue prime (value s .y) (value s .inverse)) 1
  control : ProductControls base s
  outside : ∀ p, ¬(callFrame s).Contains p → ¬(slotRegion s .outputX).Contains p →
    ¬(slotRegion s .outputY).Contains p → t.mem.cells p = s.mem.cells p

theorem execute_products {base : Addr} {s : CPU}
    (pc : s.pc = base + 70#64) (r : Resources base s) (g : ProductGeometry s)
    (x : value s .x < prime) (y : value s .y < prime) (inverse : value s .inverse < prime) (one : value s .rawOne = 1) :
    Replay (imagesAt base) s (allProductEvents s) (afterProducts s) ∧ ProductsComplete base s (afterProducts s) := by
  let s1 := performed 0 s
  let s2 := performed 1 s1
  let s3 := performed 2 s2
  let s4 := performed 3 s3
  obtain ⟨first, ar, aReady⟩ := execute_ready_product (i := 0) (s := s) pc r x inverse
  have af : Registers s s1 := ar.registers
  have aValue : value s1 .outputX = referenceValue prime (value s .x) (value s .inverse) := ar.value
  have aOne : value s1 .rawOne = 1 := (product_keeps ar r .rawOne g.leftOne).trans one
  have aY : value s1 .y = value s .y := product_keeps ar r .y g.leftY
  have aInv : value s1 .inverse = value s .inverse := product_keeps ar r .inverse g.leftInv
  have aReduced : value s1 .outputX < prime := by rw [aValue]; exact residue_bounded _ _
  obtain ⟨second, br, bReady⟩ := execute_ready_product (i := 1) (s := s1) ar.pc aReady aReduced
    (by change value s1 .rawOne < prime; rw [aOne]; decide +kernel)
  have ab : Registers s s2 := af.trans br.registers
  have bY : value s2 .y = value s .y := by
    rw [← aY]
    apply product_keeps br aReady
    change (slotRegion s1 .outputX).Disjoint (slotRegion s1 .y)
    rw [af.slot, af.slot]
    exact g.leftY
  have bInv : value s2 .inverse = value s .inverse := by
    rw [← aInv]
    apply product_keeps br aReady
    change (slotRegion s1 .outputX).Disjoint (slotRegion s1 .inverse)
    rw [af.slot, af.slot]
    exact g.leftInv
  have bOne : value s2 .rawOne = 1 := by
    rw [← aOne]
    apply product_keeps br aReady
    change (slotRegion s1 .outputX).Disjoint (slotRegion s1 .rawOne)
    rw [af.slot, af.slot]
    exact g.leftOne
  obtain ⟨third, cr, cReady⟩ := execute_ready_product (i := 2) (s := s2) br.pc bReady
    (by change value s2 .y < prime; rwa [bY]) (by change value s2 .inverse < prime; rwa [bInv])
  have abc : Registers s s3 := ab.trans cr.registers
  have cOne : value s3 .rawOne = 1 := by
    rw [← bOne]
    apply product_keeps cr bReady
    change (slotRegion s2 .outputY).Disjoint (slotRegion s2 .rawOne)
    rw [ab.slot, ab.slot]
    exact g.rightOne
  have cValue : value s3 .outputY = referenceValue prime (value s2 .y) (value s2 .inverse) := cr.value
  have cReduced : value s3 .outputY < prime := by rw [cValue]; exact residue_bounded _ _
  obtain ⟨fourth, dr, _⟩ := execute_ready_product (i := 3) (s := s3) cr.pc cReady cReduced
    (by change value s3 .rawOne < prime; rw [cOne]; decide +kernel)
  have cX : value s3 .outputX = value s2 .outputX := by
    apply product_keeps cr bReady
    change (slotRegion s2 .outputY).Disjoint (slotRegion s2 .outputX)
    rw [ab.slot, ab.slot]
    exact g.rightLeft
  have dX : value s4 .outputX = value s3 .outputX := by
    apply product_keeps dr cReady
    change (slotRegion s3 .outputY).Disjoint (slotRegion s3 .outputX)
    rw [abc.slot, abc.slot]
    exact g.rightLeft
  refine ⟨((first.append second).append third).append fourth, dr.pc, abc.trans dr.registers, ?_, ?_, ⟨ar, br, cr, dr⟩, ?_⟩
  · change value s4 .outputX = _
    rw [dX, cX]
    have bValue : value s2 .outputX = referenceValue prime (value s1 .outputX) (value s1 .rawOne) := br.value
    rw [bValue, aOne, aValue]
  · change value s4 .outputY = _
    have dValue : value s4 .outputY = referenceValue prime (value s3 .outputY) (value s3 .rawOne) := dr.value
    have cValue : value s3 .outputY = referenceValue prime (value s2 .y) (value s2 .inverse) := cr.value
    rw [dValue, cOne, cValue, bY, bInv]
  · intro p stack left right
    have area (t : CPU) (h : Registers s t) : ¬(callFrame t).Contains p := by
      unfold callFrame
      rw [h.stack]
      exact stack
    exact (dr.outside p (area s3 abc) (by change ¬(slotRegion s3 .outputY).Contains p; rwa [abc.slot])).trans
      ((cr.outside p (area s2 ab) (by change ¬(slotRegion s2 .outputY).Contains p; rwa [ab.slot])).trans
        ((br.outside p (area s1 af) (by change ¬(slotRegion s1 .outputX).Contains p; rwa [af.slot])).trans
          (ar.outside p stack left)))

end Crypto.P256.PointAffine.RISCV64
