import Proofs.P256PointAffine.ARMProductResources

namespace Crypto.P256.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModMul (referenceValue)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] productRun

theorem FrameRegisters.trans {s t u : State} (a : FrameRegisters s t) (b : FrameRegisters t u) : FrameRegisters s u :=
  ⟨b.stack.trans a.stack, b.input.trans a.input, b.output.trans a.output, b.modulus.trans a.modulus⟩

theorem FrameRegisters.slot {s t : State} (h : FrameRegisters s t) (op : Operand) :
    slotRegion t op = slotRegion s op := by unfold slotRegion; rw [h.address]

structure ProductGeometry (s : State) : Prop where
  leftY : (slotRegion s .outputX).Disjoint (slotRegion s .y)
  leftInv : (slotRegion s .outputX).Disjoint (slotRegion s .inverse)
  leftOne : (slotRegion s .outputX).Disjoint (slotRegion s .rawOne)
  rightOne : (slotRegion s .outputY).Disjoint (slotRegion s .rawOne)
  rightLeft : (slotRegion s .outputY).Disjoint (slotRegion s .outputX)

theorem product_outside {base : BitVec 64} {i : ProductIndex} {s t : State} {words : Crypto.P256.ModAdd.Words}
    (h : ProductResult base i s t words) (r : Resources base s)
    (p : BitVec 64) (outside : ¬(slotRegion s (product i).output).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  have delta := caller_outside_delta _ (r.slotValid (product i).output) p outside
  rw [h.memory]
  exact writeWords_outside _ _ _ 4 _ delta

def afterProducts (s : State) : State :=
  productRun 3 (productRun 2 (productRun 1 (productRun 0 s)))

def allProductEvents (s : State) : List InstructionObservation :=
  let s1 := productRun 0 s
  let s2 := productRun 1 s1
  let s3 := productRun 2 s2
  ((productEvents 0 s ++ productEvents 1 s1) ++ productEvents 2 s2) ++ productEvents 3 s3

structure ProductControls (base : BitVec 64) (s : State) : Prop where
  s0 : Resources base s
  s1 : Resources base (productRun 0 s)
  s2 : Resources base (productRun 1 (productRun 0 s))
  s3 : Resources base (productRun 2 (productRun 1 (productRun 0 s)))
  live4 : (afterProducts s).status = .Running
  pc1 : (productRun 0 s).pc = base + 100#64
  pc2 : (productRun 1 (productRun 0 s)).pc = base + 120#64
  pc3 : (productRun 2 (productRun 1 (productRun 0 s))).pc = base + 140#64
  frame1 : FrameRegisters s (productRun 0 s)
  frame2 : FrameRegisters s (productRun 1 (productRun 0 s))
  frame3 : FrameRegisters s (productRun 2 (productRun 1 (productRun 0 s)))

structure ProductsComplete (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 160#64
  live : t.status = .Running
  frame : FrameRegisters s t
  x : value t .outputX = referenceValue prime (referenceValue prime (value s .x) (value s .inverse)) 1
  y : value t .outputY = referenceValue prime (referenceValue prime (value s .y) (value s .inverse)) 1
  control : ProductControls base s
  outside : ∀ p, ¬(slotRegion s .outputX).Contains p → ¬(slotRegion s .outputY).Contains p →
    t.mem.cells p = s.mem.cells p

set_option maxHeartbeats 8500000 in
theorem execute_products {base : BitVec 64} {s : State}
    (pc : s.pc = base + 80#64) (r : Resources base s) (g : ProductGeometry s)
    (x : value s .x < prime) (y : value s .y < prime) (inverse : value s .inverse < prime)
    (one : value s .rawOne = 1) :
    LinkedExecution (imageAt base) s (allProductEvents s) (afterProducts s) ∧ ProductsComplete base s (afterProducts s) := by
  let s1 := productRun 0 s
  let s2 := productRun 1 s1
  let s3 := productRun 2 s2
  let s4 := productRun 3 s3
  obtain ⟨aWord, a, ar, aReady, aValue⟩ :=
    execute_ready_product (i := 0) (s := s) pc r x inverse
  have af : FrameRegisters s s1 := ar.frame
  change value s1 .outputX = referenceValue prime (value s .x) (value s .inverse) at aValue
  have aOne : value s1 .rawOne = 1 := (product_keeps ar r .rawOne g.leftOne).trans one
  have aY : value s1 .y = value s .y := product_keeps ar r .y g.leftY
  have aInv : value s1 .inverse = value s .inverse := product_keeps ar r .inverse g.leftInv
  have aReduced : value s1 .outputX < prime := by
    change value s1 .outputX = _ at aValue
    rw [aValue]
    exact residue_bounded _ _
  obtain ⟨bWord, b, br, bReady, bValue⟩ :=
    execute_ready_product (i := 1) (s := s1) ar.pc aReady aReduced (by change value s1 .rawOne < prime; rw [aOne]; decide +kernel)
  have ab : FrameRegisters s s2 := af.trans br.frame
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
  obtain ⟨cWord, c, cr, cReady, cValue⟩ :=
    execute_ready_product (i := 2) (s := s2) br.pc bReady (by change value s2 .y < prime; rwa [bY]) (by change value s2 .inverse < prime; rwa [bInv])
  have abc : FrameRegisters s s3 := ab.trans cr.frame
  have cOne : value s3 .rawOne = 1 := by
    rw [← bOne]
    apply product_keeps cr bReady
    change (slotRegion s2 .outputY).Disjoint (slotRegion s2 .rawOne)
    rw [ab.slot, ab.slot]
    exact g.rightOne
  have cReduced : value s3 .outputY < prime := by
    change value s3 .outputY = _ at cValue
    rw [cValue]
    exact residue_bounded _ _
  obtain ⟨dWord, d, dr, _, dValue⟩ :=
    execute_ready_product (i := 3) (s := s3) cr.pc cReady cReduced (by change value s3 .rawOne < prime; rw [cOne]; decide +kernel)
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
  refine ⟨((a.append b).append c).append d, dr.pc, dr.live, abc.trans dr.frame, ?_, ?_,
    ⟨r, aReady, bReady, cReady, dr.live, ar.pc, br.pc, cr.pc, af, ab, abc⟩, ?_⟩
  · change value s4 .outputX = _
    rw [dX, cX]
    change value s2 .outputX = referenceValue prime (value s1 .outputX) (value s1 .rawOne) at bValue
    rw [bValue, aOne, aValue]
  · change value s4 .outputY = _
    change value s4 .outputY = referenceValue prime (value s3 .outputY) (value s3 .rawOne) at dValue
    change value s3 .outputY = referenceValue prime (value s2 .y) (value s2 .inverse) at cValue
    rw [dValue, cOne, cValue, bY, bInv]
  · intro p left right
    exact (product_outside dr cReady p (by change ¬(slotRegion s3 .outputY).Contains p; rwa [abc.slot])).trans
      ((product_outside cr bReady p (by change ¬(slotRegion s2 .outputY).Contains p; rwa [ab.slot])).trans
        ((product_outside br aReady p (by change ¬(slotRegion s1 .outputX).Contains p; rwa [af.slot])).trans
          (product_outside ar r p left)))

end Crypto.P256.PointAffine.ARM64
