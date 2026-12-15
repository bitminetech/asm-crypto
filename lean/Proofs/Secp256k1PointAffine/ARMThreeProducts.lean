import Proofs.Secp256k1PointAffine.ARMProductResources

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModMul (referenceValue)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] productRun

theorem FrameRegisters.trans {s t u : State} (a : FrameRegisters s t) (b : FrameRegisters t u) : FrameRegisters s u :=
  ⟨b.stack.trans a.stack, b.input.trans a.input, b.output.trans a.output, b.modulus.trans a.modulus,
    b.x23.trans a.x23, b.x24.trans a.x24, b.x25.trans a.x25, b.x26.trans a.x26, b.x27.trans a.x27, b.x28.trans a.x28⟩

theorem FrameRegisters.slot {s t : State} (h : FrameRegisters s t) (op : Operand) :
    slotRegion t op = slotRegion s op := by unfold slotRegion; rw [h.address]

structure ProductGeometry (s : State) : Prop where
  decodedX : (slotRegion s .decoded).Disjoint (slotRegion s .x)
  decodedY : (slotRegion s .decoded).Disjoint (slotRegion s .y)
  leftY : (slotRegion s .outputX).Disjoint (slotRegion s .y)
  leftDecoded : (slotRegion s .outputX).Disjoint (slotRegion s .decoded)
  rightLeft : (slotRegion s .outputY).Disjoint (slotRegion s .outputX)

theorem product_outside {base : BitVec 64} {i : ProductIndex} {s t : State} {words : Crypto.P256.ModAdd.Words}
    (h : ProductResult base i s t words) (r : Resources base s)
    (p : BitVec 64) (outside : ¬(slotRegion s (product i).output).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  have delta := caller_outside_delta _ (r.slotValid (product i).output) p outside
  rw [h.memory]
  exact writeWords_outside _ _ _ 4 _ delta

def afterProducts (s : State) : State :=
  productRun 2 (productRun 1 (productRun 0 s))

def allProductEvents (s : State) : List InstructionObservation :=
  let s1 := productRun 0 s
  let s2 := productRun 1 s1
  (productEvents 0 s ++ productEvents 1 s1) ++ productEvents 2 s2

structure ProductControls (base : BitVec 64) (s : State) : Prop where
  s0 : Resources base s
  s1 : Resources base (productRun 0 s)
  s2 : Resources base (productRun 1 (productRun 0 s))
  live3 : (afterProducts s).status = .Running
  pc1 : (productRun 0 s).pc = base + 84#64
  pc2 : (productRun 1 (productRun 0 s)).pc = base + 104#64
  frame1 : FrameRegisters s (productRun 0 s)
  frame2 : FrameRegisters s (productRun 1 (productRun 0 s))

structure ProductsComplete (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 124#64
  live : t.status = .Running
  frame : FrameRegisters s t
  success : t.readReg64 .x0 = 0
  x : value t .outputX = referenceValue prime (value s .x) (referenceValue prime (value s .inverse) 1)
  y : value t .outputY = referenceValue prime (value s .y) (referenceValue prime (value s .inverse) 1)
  control : ProductControls base s
  outside : ∀ p, ¬(slotRegion s .decoded).Contains p → ¬(slotRegion s .outputX).Contains p → ¬(slotRegion s .outputY).Contains p →
    t.mem.cells p = s.mem.cells p

set_option maxHeartbeats 8500000 in
theorem execute_products {base : BitVec 64} {s : State}
    (pc : s.pc = base + 64#64) (r : Resources base s) (g : ProductGeometry s)
    (x : value s .x < prime) (y : value s .y < prime) (inverse : value s .inverse < prime)
    (one : value s .rawOne = 1) :
    LinkedExecution (imageAt base) s (allProductEvents s) (afterProducts s) ∧ ProductsComplete base s (afterProducts s) := by
  let s1 := productRun 0 s
  let s2 := productRun 1 s1
  let s3 := productRun 2 s2
  obtain ⟨_, a, ar, ra, av⟩ := execute_ready_product (i := 0) (s := s) pc r inverse
    (by change value s .rawOne < prime; rw [one]; decide +kernel)
  have af : FrameRegisters s s1 := ar.frame
  change value s1 .decoded = referenceValue prime (value s .inverse) (value s .rawOne) at av
  rw [one] at av
  have aX : value s1 .x = value s .x := product_keeps ar r .x g.decodedX
  have aY : value s1 .y = value s .y := product_keeps ar r .y g.decodedY
  have small : value s1 .decoded < prime := by rw [av]; exact residue_bounded _ _
  obtain ⟨_, b, br, rb, bv⟩ := execute_ready_product (i := 1) (s := s1) ar.pc ra
    (by change value s1 .x < prime; rwa [aX]) small
  have ab := af.trans br.frame
  have bY : value s2 .y = value s1 .y := by
    apply product_keeps br ra
    change (slotRegion s1 .outputX).Disjoint (slotRegion s1 .y)
    rw [af.slot, af.slot]
    exact g.leftY
  have bD : value s2 .decoded = value s1 .decoded := by
    apply product_keeps br ra
    change (slotRegion s1 .outputX).Disjoint (slotRegion s1 .decoded)
    rw [af.slot, af.slot]
    exact g.leftDecoded
  obtain ⟨_, c, cr, _, cv⟩ := execute_ready_product (i := 2) (s := s2) br.pc rb
    (by change value s2 .y < prime; rwa [bY, aY]) (by change value s2 .decoded < prime; rwa [bD])
  have cX : value s3 .outputX = value s2 .outputX := by
    apply product_keeps cr rb
    change (slotRegion s2 .outputY).Disjoint (slotRegion s2 .outputX)
    rw [ab.slot, ab.slot]
    exact g.rightLeft
  refine ⟨(a.append b).append c, cr.pc, cr.live, ab.trans cr.frame, cr.success, ?_, ?_,
    ⟨r, ra, rb, cr.live, ar.pc, br.pc, af, ab⟩, ?_⟩
  · change value s3 .outputX = _
    change value s2 .outputX = referenceValue prime (value s1 .x) (value s1 .decoded) at bv
    rw [cX, bv, aX, av]
  · change value s3 .outputY = _
    change value s3 .outputY = referenceValue prime (value s2 .y) (value s2 .decoded) at cv
    rw [cv, bY, aY, bD, av]
  · intro p decoded left right
    exact (product_outside cr rb p (by change ¬(slotRegion s2 .outputY).Contains p; rwa [ab.slot])).trans
      ((product_outside br ra p (by change ¬(slotRegion s1 .outputX).Contains p; rwa [af.slot])).trans
        (product_outside ar r p decoded))

end Crypto.Secp256k1.PointAffine.ARM64
