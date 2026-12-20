import Proofs.BlsFastAggregateVerifyCached.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (mov add ld sd br ins lift)

def choose : List Op := [mov 9 10,mov 19 12,mov 20 13,mov 21 14,add 22 15 8,mov 23 16,
  sd 0 23 0,ld 5 11 8,ld 24 11 16,br .eq 24 0 358]

theorem choose_shape : (code.drop 19).take 10 = choose.map Crypto.AES128CTR.RISCV64.Op.core := by
  decide +kernel

def cleared (s : CPU) := s.mem.write64 (s.reg 16) 0
def count (s : CPU) := (cleared s).read64 (s.reg 11+16)
def offset (s : CPU) := (cleared s).read64 (s.reg 11+8)
def chosen (s : CPU) :=
  let a := (s.put 9 (s.reg 10)).put 19 (s.reg 12)
  let b := (a.put 20 (s.reg 13)).put 21 (s.reg 14)
  let c := (b.put 22 (s.reg 15+8)).put 23 (s.reg 16)
  let d := (({c with mem := cleared s} : CPU).put 5 (offset s)).put 24 (count s)
  {d with pc := s.pc + if count s = 0 then 384#64 else 30#64}

theorem choose_effect (s : CPU) : execute choose s = chosen s := by
  simp (config := {decide := true}) [execute,choose,chosen,cleared,offset,count,mov,add,ld,sd,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,Width.store,CPU.write,CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,Crypto.RISCV64.Branch.taken]
  all_goals split <;> rfl

def chooseLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 2],[.fetch (s.pc+2) 2],[.fetch (s.pc+4) 2],[.fetch (s.pc+6) 2],
   [.fetch (s.pc+8) 4],[.fetch (s.pc+12) 2],[.fetch (s.pc+14) 4,.write (s.reg 16) .double],
   [.fetch (s.pc+18) 4,.read (s.reg 11+8) .double],[.fetch (s.pc+22) 4,.read (s.reg 11+16) .double],
   [.fetch (s.pc+26) 4]]

theorem choose_events (s : CPU) : observations choose s = chooseLog s := by
  simp (config := {decide := true}) [observations,choose,chooseLog,mov,add,ld,sd,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

#print axioms choose_shape
#print axioms choose_effect
#print axioms choose_events

end Crypto.BlsFastAggregateVerifyCached.RISCV64
