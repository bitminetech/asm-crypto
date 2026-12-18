import Proofs.BlsHashToG2Point.RISCVCode
import Proofs.BlsHashToG2Point.Packet
import Proofs.BlsHashToG2Point.RISCVHeader

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.RISCV64

open Crypto.Baseline (Address)

variable {l : Layout} {s : Crypto.RISCV64.CPU} {a : Input l l.msg} {b : Input l l.dst}

structure HeaderFacts (l : Layout) (a : Input l l.msg) (b : Input l l.dst) (s t : Crypto.RISCV64.CPU) : Prop where
  msg : t.reg 10#5 = a.region.base
  dst : t.reg 11#5 = b.region.base
  length : t.reg 12#5 = l.work.base
  scratch : t.reg 13#5 = l.addr .xmd
  output : t.reg 14#5 = l.addr .buffer
  work : t.reg 19#5 = l.work.base
  point : t.reg 20#5 = l.point
  stack : t.reg 2#5 = s.reg 2#5
  pc : t.pc = s.pc + 42#64
  packet : Packet l a b t.mem
  memory : t.mem = l.initialized s.mem

theorem header_memory (s : Crypto.RISCV64.CPU) :
    (headerState s).mem = writeHeader s.mem (s.reg 19#5) (s.reg 10#5) (s.reg 11#5) := by
  rfl

theorem header_ready (v : l.Valid)
    (msg : s.reg 10#5 = a.region.base) (dst : s.reg 11#5 = b.region.base)
    (len : s.reg 12#5 = l.work.base) (work : s.reg 19#5 = l.work.base) (point : s.reg 20#5 = l.point)
    (message : a.Encoded s.mem) (domain : b.Encoded s.mem) :
    HeaderFacts l a b s (headerState s) := by
  have memory := header_memory s
  rw [work,msg,dst] at memory
  have packet := Packet.prepare v message domain
  rw [← memory] at packet
  rw [initialize_eq v message domain] at memory
  have scratch : l.addr .xmd = l.work.base + 1704#64 := rfl
  have output : l.addr .buffer = l.work.base + 8#64 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,packet,memory⟩
  all_goals
    simp (config := {decide := true}) [headerState,Crypto.RISCV64.CPU.reg,Crypto.RISCV64.CPU.put,Crypto.RISCV64.CPU.write,scratch,output] at *
  all_goals assumption

#print axioms header_memory
#print axioms header_ready

end Crypto.BlsHashToG2Point.RISCV64
