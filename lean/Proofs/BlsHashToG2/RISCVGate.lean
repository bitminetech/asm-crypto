import Proofs.BlsHashToG2.RISCVCapture
import Proofs.BlsXmd.RISCVProgram
import Proofs.Poly1305.RISCV64TraceFlow

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
namespace Crypto.BlsHashToG2.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (li ld ins br lift)

def gate : List Op := [ld 5 9 16,ld 6 18 16,ins (.add 5 5 6) 2,
  li 6 4096,ins (.add 5 5 6) 2,ld 6 19 0,br .ltu 6 5 164]

theorem gate_shape : (code.drop 18).take 7 = gate.map Crypto.AES128CTR.RISCV64.Op.core := by
  decide +kernel

def needed (s : CPU) := s.mem.read64 (s.reg 9+16) + s.mem.read64 (s.reg 18+16) + 4096
def capacity (s : CPU) := s.mem.read64 (s.reg 19)

def afterGate (s : CPU) :=
  let a := s.mem.read64 (s.reg 9+16)
  let b := s.mem.read64 (s.reg 18+16)
  let t := (((s.put 5 a).put 6 b).put 5 (a+b)).put 6 4096
  let u := (t.put 5 (needed s)).put 6 (capacity s)
  {u with pc := s.pc + if (capacity s).toNat < (needed s).toNat then 182#64 else 22#64}

theorem gate_effect (s : CPU) : execute gate s = afterGate s := by
  simp (config := {decide := true}) [execute,gate,afterGate,needed,capacity,ld,li,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,BitVec.add_assoc,Crypto.RISCV64.Branch.taken,BitVec.ult]
  all_goals split <;> simp [CPU.advance,CPU.put,BitVec.add_assoc]

def gateLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4,.read (s.reg 9+16) .double],[.fetch (s.pc+4) 4,.read (s.reg 18+16) .double],
   [.fetch (s.pc+8) 2],[.fetch (s.pc+10) 2],[.fetch (s.pc+12) 2],
   [.fetch (s.pc+14) 4,.read (s.reg 19) .double],[.fetch (s.pc+18) 4]]

theorem gate_events (s : CPU) : observations gate s = gateLog s := by
  simp (config := {decide := true}) [observations,gate,gateLog,ld,li,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

#print axioms gate_shape
#print axioms gate_effect
#print axioms gate_events

end Crypto.BlsHashToG2.RISCV64
