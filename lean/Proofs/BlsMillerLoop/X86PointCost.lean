import Proofs.BlsMillerLoop.X86PointRun
import Proofs.BlsMillerLoop.X86PointEntry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerDouble (infinity)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

def doubleLimit : Nat :=
  BlsMillerDouble.X86_64.capture.length +
    max (BlsMillerDouble.X86_64.bodyCount false) (BlsMillerDouble.X86_64.bodyCount true) +
    BlsMillerDouble.X86_64.release.length

def addLimit : Nat :=
  BlsMillerAdd.X86_64.capture.length + BlsMillerAdd.X86_64.bodyCount + BlsMillerAdd.X86_64.release.length

variable {b : Buffers} {s t : X86.Cpu} {i : Nat} {left right : List Row} {r : Row} {f : Fp12}

theorem double_limit (s : X86.Cpu) : BlsMillerDouble.X86_64.traceBound s ≤ doubleLimit := by
  unfold BlsMillerDouble.X86_64.traceBound doubleLimit
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  generalize infinity _ _ = flag
  cases flag
  · exact le_max_left _ _
  · exact le_max_right _ _

omit [FeatureProfile] in
theorem DoubleArgs.route (a : DoubleArgs b left.length s)
    (h : Walk b (memory s) false left (r::right) f) :
    infinity (BlsMillerDouble.X86_64.locations s) (memory s) =
      EthLib.Cryptography.FieldOps.isZero r.point.z := by
  have eq : (BlsMillerDouble.X86_64.locations s).t = b.row left.length + 288#64 := a.state
  rw [infinity,BlsMiller.point,eq,h.focus.point.decode_eq]

omit [FeatureProfile] in
theorem DoubleArgs.sameLayout (a : DoubleArgs b i s) (d : DoubleArgs b i t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    BlsMillerDouble.X86_64.locations s = BlsMillerDouble.X86_64.locations t := by
  simp only [BlsMillerDouble.X86_64.locations,sp,a.state,d.state,a.scalar,d.scalar,a.line,d.line]

omit [FeatureProfile] in
theorem AddArgs.sameLayout (a : AddArgs b i s) (d : AddArgs b i t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    BlsMillerAdd.X86_64.locations s = BlsMillerAdd.X86_64.locations t := by
  simp only [BlsMillerAdd.X86_64.locations,sp,a.state,d.state,a.affine,d.affine,a.scalar,d.scalar,a.line,d.line]

#print axioms double_limit
#print axioms DoubleArgs.route
#print axioms DoubleArgs.sameLayout
#print axioms AddArgs.sameLayout

end Crypto.BlsMillerLoop.X86_64
