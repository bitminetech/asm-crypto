import Proofs.BlsMillerLoop.RISCVPointRun
import Proofs.BlsMillerLoop.RISCVPointEntry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerDouble (infinity)

def doubleLimit : Nat :=
  BlsMillerDouble.RISCV64.captureOps.length +
    max (BlsMillerDouble.RISCV64.bodyCount false) (BlsMillerDouble.RISCV64.bodyCount true) +
    BlsMillerDouble.RISCV64.releaseOps.length

def addLimit : Nat :=
  BlsMillerAdd.RISCV64.traceBound

variable {b : Buffers} {s t : Crypto.RISCV64.CPU} {i : Nat} {left right : List Row} {r : Row} {f : Fp12}

theorem double_limit (s : Crypto.RISCV64.CPU) : BlsMillerDouble.RISCV64.traceBound s ≤ doubleLimit := by
  unfold BlsMillerDouble.RISCV64.traceBound doubleLimit
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  generalize infinity _ _ = flag
  cases flag
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem DoubleArgs.route (a : DoubleArgs b left.length s)
    (h : Walk b (memory s) false left (r::right) f) :
    infinity (BlsMillerDouble.RISCV64.locations s) (memory s) =
      EthLib.Cryptography.FieldOps.isZero r.point.z := by
  have eq : (BlsMillerDouble.RISCV64.locations s).t = b.row left.length + 288#64 := a.state
  rw [infinity,BlsMiller.point,eq,h.focus.point.decode_eq]

theorem DoubleArgs.sameLayout (a : DoubleArgs b i s) (d : DoubleArgs b i t)
    (sp : s.reg 2 = t.reg 2) :
    BlsMillerDouble.RISCV64.locations s = BlsMillerDouble.RISCV64.locations t := by
  simp only [BlsMillerDouble.RISCV64.locations,sp,a.state,d.state,a.scalar,d.scalar,a.line,d.line]

theorem AddArgs.sameLayout (a : AddArgs b i s) (d : AddArgs b i t)
    (sp : s.reg 2 = t.reg 2) :
    BlsMillerAdd.RISCV64.locations s = BlsMillerAdd.RISCV64.locations t := by
  simp only [BlsMillerAdd.RISCV64.locations,sp,a.state,d.state,a.affine,d.affine,a.scalar,d.scalar,a.line,d.line]

#print axioms double_limit
#print axioms DoubleArgs.route
#print axioms DoubleArgs.sameLayout
#print axioms AddArgs.sameLayout

end Crypto.BlsMillerLoop.RISCV64
