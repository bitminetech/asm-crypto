import Proofs.Secp256k1PointAffine.X86ProductResources

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModMul (referenceValue)

set_option maxRecDepth 18500
set_option maxHeartbeats 8500000

attribute [local irreducible] performed

theorem Registers.trans {s t u : Cpu} (one : Registers s t) (two : Registers t u) : Registers s u :=
  ⟨two.stack.trans one.stack, two.input.trans one.input, two.output.trans one.output, two.table.trans one.table,
    two.r12.trans one.r12, two.r13.trans one.r13, two.r14.trans one.r14⟩

structure ProductGeometry (s : Cpu) : Prop where
  decodedX : (slotRegion s .decoded).Disjoint (slotRegion s .x)
  decodedY : (slotRegion s .decoded).Disjoint (slotRegion s .y)
  leftY : (slotRegion s .outputX).Disjoint (slotRegion s .y)
  leftDecoded : (slotRegion s .outputX).Disjoint (slotRegion s .decoded)
  rightLeft : (slotRegion s .outputY).Disjoint (slotRegion s .outputX)

def afterProducts (s : Cpu) : Cpu := performed 2 (performed 1 (performed 0 s))

def allProductEvents (s : Cpu) : List Event :=
  let s1 := performed 0 s
  let s2 := performed 1 s1
  (productEvents 0 s ++ productEvents 1 s1) ++ productEvents 2 s2

structure ProductControls (base : Val) (a : Authority) (s : Cpu) : Prop where
  s0 : Resources base a s
  s1 : Resources base a (performed 0 s)
  s2 : Resources base a (performed 1 (performed 0 s))
  r0 : ProductResult base 0 s (performed 0 s)
  r1 : ProductResult base 1 (performed 0 s) (performed 1 (performed 0 s))
  r2 : ProductResult base 2 (performed 1 (performed 0 s)) (performed 2 (performed 1 (performed 0 s)))

structure ProductsComplete (base : Val) (a : Authority) (s t : Cpu) : Prop where
  pc : t.rip = base + 140#64
  live : t.ms = none
  frame : Registers s t
  success : t.regs.get .rax = 0
  x : value t .outputX = referenceValue prime (value s .x) (referenceValue prime (value s .inverse) 1)
  y : value t .outputY = referenceValue prime (value s .y) (referenceValue prime (value s .inverse) 1)
  control : ProductControls base a s
  outside : ∀ p, ¬(callFrame s).Contains p → ¬(slotRegion s .decoded).Contains p → ¬(slotRegion s .outputX).Contains p →
    ¬(slotRegion s .outputY).Contains p → t.mem.read p = s.mem.read p

theorem execute_products {base : Val} {a : Authority} {s : Cpu}
    (pc : s.rip = base + 79#64) (r : Resources base a s) (g : ProductGeometry s)
    (inverse : value s .inverse < prime) (one : value s .rawOne = 1) :
    LinkedReplay (family base) a s (allProductEvents s) (afterProducts s) ∧ ProductsComplete base a s (afterProducts s) := by
  let s1 := performed 0 s
  let s2 := performed 1 s1
  let s3 := performed 2 s2
  obtain ⟨first, ar, aReady⟩ := execute_ready_product (i := 0) (s := s) pc r
    (by change value s .rawOne < prime; rw [one]; decide +kernel)
  have af : Registers s s1 := ar.registers
  have aValue : value s1 .decoded = referenceValue prime (value s .inverse) 1 := by
    rw [← one]
    exact ar.value
  have aX : value s1 .x = value s .x := product_keeps ar r .x g.decodedX
  have aY : value s1 .y = value s .y := product_keeps ar r .y g.decodedY
  have aReduced : value s1 .decoded < prime := by rw [aValue]; exact residue_bounded _ _
  obtain ⟨second, br, bReady⟩ := execute_ready_product (i := 1) (s := s1) ar.pc aReady aReduced
  have ab : Registers s s2 := af.trans br.registers
  have bY : value s2 .y = value s .y := by
    rw [← aY]
    apply product_keeps br aReady
    change (slotRegion s1 .outputX).Disjoint (slotRegion s1 .y)
    rw [af.slot, af.slot]
    exact g.leftY
  have bInv : value s2 .decoded = value s1 .decoded := by
    apply product_keeps br aReady
    change (slotRegion s1 .outputX).Disjoint (slotRegion s1 .decoded)
    rw [af.slot, af.slot]
    exact g.leftDecoded
  obtain ⟨third, cr, _⟩ := execute_ready_product (i := 2) (s := s2) br.pc bReady
    (bInv.symm ▸ aReduced : value s2 .decoded < prime)
  have cX : value s3 .outputX = value s2 .outputX := by
    apply product_keeps cr bReady
    change (slotRegion s2 .outputY).Disjoint (slotRegion s2 .outputX)
    rw [ab.slot, ab.slot]
    exact g.rightLeft
  refine ⟨(first.append second).append third, cr.pc, cr.live, ab.trans cr.registers, cr.status, ?_, ?_,
    ⟨r, aReady, bReady, ar, br, cr⟩, ?_⟩
  · change value s3 .outputX = _
    have bValue : value s2 .outputX = referenceValue prime (value s1 .x) (value s1 .decoded) := br.value
    rw [cX, bValue, aX, aValue]
  · change value s3 .outputY = _
    have cValue : value s3 .outputY = referenceValue prime (value s2 .y) (value s2 .decoded) := cr.value
    rw [cValue, bY, bInv, aValue]
  · intro p stack decoded left right
    have area (t : Cpu) (h : Registers s t) : ¬(callFrame t).Contains p := by
      unfold callFrame
      rw [h.stack]
      exact stack
    exact (cr.outside p (area s2 ab) (by change ¬(slotRegion s2 .outputY).Contains p; rwa [ab.slot])).trans
      ((br.outside p (area s1 af) (by change ¬(slotRegion s1 .outputX).Contains p; rwa [af.slot])).trans
        (ar.outside p stack decoded))

end Crypto.Secp256k1.PointAffine.X86_64
