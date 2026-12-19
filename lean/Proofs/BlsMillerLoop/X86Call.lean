import Proofs.BlsMillerLoop.X86Ports
import Proofs.BlsMillerLoop.X86Code

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86

def entered (base : Word) (site : Nat) (delta : Int) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site+5))
    rip := base + BitVec.ofInt 64 delta}

theorem call_effect (base : Word) (site : Nat) (delta : Int) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site) (live : s.ms = none)
    (safe : canonical (base + BitVec.ofInt 64 delta) = true) :
    X86.step (call site delta) s = entered base site delta s := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 (delta-site-5) = base + BitVec.ofInt 64 delta := by
    rw [pc,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofInt_natCast,show 5#64 = BitVec.ofInt 64 5 by rfl]
    rw [← BitVec.ofInt_add,← BitVec.ofInt_add]
    congr 2
    omega
  have link : s.rip + 5#64 = base + BitVec.ofNat 64 (site+5) := by
    rw [pc,BitVec.add_assoc,BitVec.ofNat_add]
  rw [call,step_call_rel _ live (by rw [target];exact safe),entered,target,link]
  rfl

variable {s : X86.Cpu} {b : Buffers} {i : Nat} (base : Word) (site : Nat) (delta : Int)

theorem call_sp : (entered base site delta s).regs.get .rsp = s.regs.get .rsp - 8#64 := by
  rfl

theorem DoubleArgs.called (h : DoubleArgs b i s) :
    DoubleArgs b i (entered base site delta s) :=
  ⟨h.state,h.scalar,h.line⟩

theorem AddArgs.called (h : AddArgs b i s) :
    AddArgs b i (entered base site delta s) :=
  ⟨h.state,h.affine,h.scalar,h.line⟩

#print axioms call_effect
#print axioms call_sp
#print axioms DoubleArgs.called
#print axioms AddArgs.called

end Crypto.BlsMillerLoop.X86_64
