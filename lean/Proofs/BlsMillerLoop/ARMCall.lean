import Proofs.BlsMillerLoop.ARMPorts
import Proofs.BlsMillerLoop.ARMCode
import Proofs.Poly1305.ARM64Linked

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)

def entered (base : Word) (site : Nat) (delta : Int) (s : Arm64.State) :=
  (s.writeReg64 .lr (base + BitVec.ofNat 64 (site+4))).setPC (base + BitVec.ofInt 64 delta)

theorem call_effect (base : Word) (site : Nat) (delta : Int) (s : Arm64.State)
    (pc : s.pc = base + BitVec.ofNat 64 site) :
    execute (call site delta) s = entered base site delta s := by
  have disp : BitVec.ofNat 64 site + BitVec.ofInt 64 (delta-site) = BitVec.ofInt 64 delta := by
    rw [← BitVec.ofInt_natCast,← BitVec.ofInt_add]
    congr 1
    omega
  rw [call,call_state,pc,BitVec.add_assoc,BitVec.add_assoc,disp,entered,BitVec.ofNat_add]

theorem call_link (base : Word) (site : Nat) (delta : Int) (s : Arm64.State) :
    (entered base site delta s).readReg64 .lr = base + BitVec.ofNat 64 (site+4) := by
  simp [entered,Arm64.State.readReg64,Arm64.State.writeReg64,Arm64.State.setPC,
    Arm64.RegFile.read,Arm64.RegFile.write]

variable {s : Arm64.State} {b : Buffers} {i : Nat} (base : Word) (site : Nat) (delta : Int)

theorem call_sp : (entered base site delta s).sp = s.sp := by
  rfl

theorem DoubleArgs.called (h : DoubleArgs b i s) :
    DoubleArgs b i (entered base site delta s) :=
  ⟨h.state,h.scalar,h.line⟩

theorem AddArgs.called (h : AddArgs b i s) :
    AddArgs b i (entered base site delta s) :=
  ⟨h.state,h.affine,h.scalar,h.line⟩

#print axioms call_effect
#print axioms call_link
#print axioms call_sp
#print axioms DoubleArgs.called
#print axioms AddArgs.called

end Crypto.BlsMillerLoop.ARM64
