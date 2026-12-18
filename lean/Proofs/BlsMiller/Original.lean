import Proofs.BlsMiller.Footprint
import Proofs.BlsMillerDouble.Native
import Proofs.BlsMillerAdd.Native

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace Crypto.BlsMiller

open Crypto.BlsG2Double (readPoint)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)

structure Original (l : Layout) (m n : Arm64.Memory) : Prop where
  state : readPoint n l.t = readPoint m l.t
  scalar : readFp2 n l.p = readFp2 m l.p
  affine : l.addition = true → readQ n l.q = readQ m l.q

variable {l : Layout} {m n : Arm64.Memory} {own : Nat}

theorem Space.original (a : Space l own)
    (frame : ∀ p, ¬(l.stack own).Contains p → n.cells p = m.cells p) :
    Original l m n := by
  have slot (k : Slot) (fit : l.fits k) (ext : k.bank ≠ .work) :
      readFp2 n (l.slot k).base = readFp2 m (l.slot k).base :=
    fp2_bytes_agree _ _ (Layout.slot_valid a.valid fit) fun p hit =>
      frame p (fun h => a.stackBank _ ext p ⟨h,Layout.inside a.valid fit p hit⟩)
  constructor
  · have x := slot .x (by change 96 ≤ 288; decide) (by decide)
    change readFp2 n (l.t + 0#64) = readFp2 m (l.t + 0#64) at x
    rw [BitVec.add_zero] at x
    have y : readFp2 n (l.t + 96#64) = readFp2 m (l.t + 96#64) :=
      slot .y (by change 192 ≤ 288; decide) (by decide)
    have z : readFp2 n (l.t + 192#64) = readFp2 m (l.t + 192#64) :=
      slot .z (by change 288 ≤ 288; decide) (by decide)
    rw [readPoint, readPoint, x, y, z]
  · exact fp2_bytes_agree _ _ a.scalar (fun p hit => frame p (fun h => a.stackP p ⟨h,hit⟩))
  · intro add
    have x := slot .qx (by simp [Layout.fits,Layout.bank,Slot.index,Slot.bank,add]) (by decide)
    have y := slot .qy (by simp [Layout.fits,Layout.bank,Slot.index,Slot.bank,add]) (by decide)
    change readFp2 n (l.q + 0#64) = readFp2 m (l.q + 0#64) at x
    rw [BitVec.add_zero] at x
    exact congrArg₂ G2Xy.mk (congrArg BlsFp2Add.Coefficients.bytes x)
      (congrArg BlsFp2Add.Coefficients.bytes y)

theorem Original.inputs (h : Original l m n) (args : Inputs l m) : Inputs l n := by
  refine ⟨h.state.symm ▸ args.state,?_,?_,?_⟩
  · rw [scalarValue,h.scalar]
    exact args.scalar
  · intro add
    rw [h.affine add]
    exact args.qx add
  · intro add
    rw [h.affine add]
    exact args.qy add

theorem Original.infinity (h : Original l m n) :
    BlsMillerDouble.infinity l n = BlsMillerDouble.infinity l m := by
  rw [BlsMillerDouble.infinity,point,h.state]
  rfl

theorem Original.double (h : Original l m n) :
    BlsMillerDouble.result l n = BlsMillerDouble.result l m := by
  simp only [BlsMillerDouble.result,readP,h.state,h.scalar]

theorem Original.add (h : Original l m n) (add : l.addition = true) :
    BlsMillerAdd.result l n = BlsMillerAdd.result l m := by
  simp only [BlsMillerAdd.result,readP,h.state,h.scalar,h.affine add]

#print axioms Space.original
#print axioms Original.inputs
#print axioms Original.infinity
#print axioms Original.double
#print axioms Original.add

end Crypto.BlsMiller
