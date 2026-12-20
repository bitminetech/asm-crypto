import Proofs.BlsFastAggregateVerifyCached.RISCVCode
import Proofs.BlsXmd.RISCVProgram
import Proofs.Poly1305.RISCV64TraceFlow

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (li ld ins br lift)

def gate : List Op := [ld 5 13 16,
  li 6 8192,ins (.add 5 5 6) 2,ld 6 15 0,br .ltu 6 5 420]

theorem gate_shape : (code.drop 14).take 5 = gate.map Crypto.AES128CTR.RISCV64.Op.core := by
  decide +kernel

def needed (s : CPU) := s.mem.read64 (s.reg 13+16) + 8192
def capacity (s : CPU) := s.mem.read64 (s.reg 15)

def afterGate (s : CPU) :=
  let a := s.mem.read64 (s.reg 13+16)
  let t := (s.put 5 a).put 6 8192
  let u := (t.put 5 (needed s)).put 6 (capacity s)
  {u with pc := s.pc + if (capacity s).toNat < (needed s).toNat then 432#64 else 16#64}

theorem gate_effect (s : CPU) : execute gate s = afterGate s := by
  simp (config := {decide := true}) [execute,gate,afterGate,needed,capacity,ld,li,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,BitVec.add_assoc,Crypto.RISCV64.Branch.taken,BitVec.ult]
  all_goals split <;> simp [CPU.advance,CPU.put,BitVec.add_assoc]

def gateLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4,.read (s.reg 13+16) .double],[.fetch (s.pc+4) 2],
   [.fetch (s.pc+6) 2],[.fetch (s.pc+8) 4,.read (s.reg 15) .double],[.fetch (s.pc+12) 4]]

theorem gate_events (s : CPU) : observations gate s = gateLog s := by
  simp (config := {decide := true}) [observations,gate,gateLog,ld,li,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

#print axioms gate_shape
#print axioms gate_effect
#print axioms gate_events

end Crypto.BlsFastAggregateVerifyCached.RISCV64
