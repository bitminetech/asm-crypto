import Proofs.BlsMillerLoop.RISCVPorts
import Proofs.BlsMillerLoop.RISCVCode

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU reg_put)

def entered (base : Word) (site : Nat) (delta : Int) (s : CPU) :=
  {s.put 1 (base + BitVec.ofNat 64 (site+4)) with pc := base + BitVec.ofInt 64 delta}

theorem call_effect (base : Word) (site : Nat) (delta : Int) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site) :
    (call delta site).step s = entered base site delta s := by
  have disp : BitVec.ofNat 64 site + BitVec.ofInt 64 (delta-site) = BitVec.ofInt 64 delta := by
    rw [← BitVec.ofInt_natCast,← BitVec.ofInt_add]
    congr 1
    omega
  change {s.put 1 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (delta-site)} = _
  rw [pc,BitVec.add_assoc,BitVec.add_assoc,disp,entered,BitVec.ofNat_add]

theorem call_link (base : Word) (site : Nat) (delta : Int) (s : CPU) :
    (entered base site delta s).reg 1 = base + BitVec.ofNat 64 (site+4) := by
  change (s.put 1 _).reg 1 = _
  rw [reg_put];simp

variable {s : Crypto.RISCV64.CPU} {b : Buffers} {i : Nat} (base : Word) (site : Nat) (delta : Int)

theorem call_sp : (entered base site delta s).reg 2 = s.reg 2 := by
  simp [entered,CPU.reg,CPU.put]

theorem DoubleArgs.called (h : DoubleArgs b i s) :
    DoubleArgs b i (entered base site delta s) :=
  by
    constructor <;> simp [entered,CPU.reg,CPU.put]
    · exact h.state
    · exact h.scalar
    · exact h.line

theorem AddArgs.called (h : AddArgs b i s) :
    AddArgs b i (entered base site delta s) :=
  by
    constructor <;> simp [entered,CPU.reg,CPU.put]
    · exact h.state
    · exact h.affine
    · exact h.scalar
    · exact h.line

#print axioms call_effect
#print axioms call_link
#print axioms call_sp
#print axioms DoubleArgs.called
#print axioms AddArgs.called

end Crypto.BlsMillerLoop.RISCV64
