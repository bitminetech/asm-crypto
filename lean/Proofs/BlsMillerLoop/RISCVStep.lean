import Proofs.BlsMillerLoop.RISCVPorts
import Proofs.BlsMillerLoop.Callee
import Proofs.BlsMillerDouble.RISCVSerial
import Proofs.BlsMillerAdd.RISCVSerial

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMiller (Inputs owned)
open EthLib.Cryptography.Bls (Fp12)

def memory (s : Crypto.RISCV64.CPU) : Arm64.Memory := s.mem

variable {s t : Crypto.RISCV64.CPU} {b : Buffers} {k : Stack} {left right : List Row} {r : Row} {f : Fp12}

theorem DoubleArgs.inputs (a : DoubleArgs b left.length s)
    (h : Walk b (memory s) false left (r :: right) f) :
    Inputs (BlsMillerDouble.RISCV64.locations s) (memory s) := h.inputs (a.row h.position)

theorem DoubleArgs.result (a : DoubleArgs b left.length s)
    (h : Walk b (memory s) false left (r :: right) f) (frame : Frame b k.full) (fits : k.fits)
    (top : s.reg 2 = k.child) (room : 1200 ≤ k.depth)
    (output : BlsMillerDouble.RISCV64.Outcome s t)
    (kept : ∀ p, ¬owned (BlsMillerDouble.RISCV64.locations s) 816 p →
      (memory t).cells p = (memory s).cells p) :
    Pending b (memory t) false left right r f := by
  refine h.after_double (a.row h.position) frame ?_ output.point output.line kept
  rw [double_stack,top]
  exact Stack.child_in fits room

theorem AddArgs.inputs (a : AddArgs b left.length s)
    (h : Walk b (memory s) true left (r :: right) f) :
    Inputs (BlsMillerAdd.RISCV64.locations s) (memory s) := h.inputs (a.row h.position)

theorem AddArgs.result (a : AddArgs b left.length s)
    (h : Walk b (memory s) true left (r :: right) f) (frame : Frame b k.full) (fits : k.fits)
    (top : s.reg 2 = k.child) (room : 2784 ≤ k.depth)
    (output : BlsMillerAdd.RISCV64.Outcome s t)
    (kept : ∀ p, ¬owned (BlsMillerAdd.RISCV64.locations s) 720 p →
      (memory t).cells p = (memory s).cells p) :
    Pending b (memory t) true left right r f := by
  refine h.after_add (a.row h.position) rfl frame ?_ output.point output.line kept
  rw [add_stack,top]
  exact Stack.child_in fits room

#print axioms DoubleArgs.inputs
#print axioms DoubleArgs.result
#print axioms AddArgs.inputs
#print axioms AddArgs.result

end Crypto.BlsMillerLoop.RISCV64
