import Proofs.BlsMillerLoop.ARMPointRun
import Proofs.BlsMillerLoop.ARMPointEntry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerDouble (infinity)

def doubleLimit : Nat :=
  BlsMillerDouble.ARM64.capture.length +
    max (BlsMillerDouble.ARM64.bodyCount false) (BlsMillerDouble.ARM64.bodyCount true) +
    BlsMillerDouble.ARM64.release.length

def addLimit : Nat :=
  BlsMillerAdd.ARM64.traceBound

variable {b : Buffers} {s t : Arm64.State} {i : Nat} {left right : List Row} {r : Row} {f : Fp12}

theorem double_limit (s : Arm64.State) : BlsMillerDouble.ARM64.traceBound s ≤ doubleLimit := by
  unfold BlsMillerDouble.ARM64.traceBound doubleLimit
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  generalize infinity _ _ = flag
  cases flag
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem DoubleArgs.route (a : DoubleArgs b left.length s)
    (h : Walk b (memory s) false left (r::right) f) :
    infinity (BlsMillerDouble.ARM64.locations s) (memory s) =
      EthLib.Cryptography.FieldOps.isZero r.point.z := by
  have eq : (BlsMillerDouble.ARM64.locations s).t = b.row left.length + 288#64 := a.state
  rw [infinity,BlsMiller.point,eq,h.focus.point.decode_eq]

theorem DoubleArgs.sameLayout (a : DoubleArgs b i s) (d : DoubleArgs b i t)
    (sp : s.sp = t.sp) :
    BlsMillerDouble.ARM64.locations s = BlsMillerDouble.ARM64.locations t := by
  simp only [BlsMillerDouble.ARM64.locations,sp,a.state,d.state,a.scalar,d.scalar,a.line,d.line]

theorem AddArgs.sameLayout (a : AddArgs b i s) (d : AddArgs b i t)
    (sp : s.sp = t.sp) :
    BlsMillerAdd.ARM64.locations s = BlsMillerAdd.ARM64.locations t := by
  simp only [BlsMillerAdd.ARM64.locations,sp,a.state,d.state,a.affine,d.affine,a.scalar,d.scalar,a.line,d.line]

#print axioms double_limit
#print axioms DoubleArgs.route
#print axioms DoubleArgs.sameLayout
#print axioms AddArgs.sameLayout

end Crypto.BlsMillerLoop.ARM64
