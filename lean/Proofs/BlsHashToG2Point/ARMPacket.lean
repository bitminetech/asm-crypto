import Proofs.BlsHashToG2Point.ARMCode
import Proofs.BlsHashToG2Point.Packet
import Proofs.BlsHashToG2Point.ARMHeader

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.ARM64

open Crypto.Baseline (Address)

variable {l : Layout} {s : Arm64.State} {a : Input l l.msg} {b : Input l l.dst}

structure HeaderFacts (l : Layout) (a : Input l l.msg) (b : Input l l.dst) (s t : Arm64.State) : Prop where
  msg : t.readReg64 .x0 = a.region.base
  dst : t.readReg64 .x1 = b.region.base
  length : t.readReg64 .x2 = l.work.base
  scratch : t.readReg64 .x3 = l.addr .xmd
  output : t.readReg64 .x4 = l.addr .buffer
  work : t.readReg64 .x21 = l.work.base
  point : t.readReg64 .x22 = l.point
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 40#64
  live : t.status = s.status
  packet : Packet l a b t.mem
  memory : t.mem = l.initialized s.mem

theorem header_memory (s : Arm64.State) :
    (headerState s).mem = writeHeader s.mem (s.readReg64 .x21) (s.readReg64 .x0) (s.readReg64 .x1) := by
  rfl

theorem header_ready (v : l.Valid)
    (msg : s.readReg64 .x0 = a.region.base) (dst : s.readReg64 .x1 = b.region.base)
    (len : s.readReg64 .x2 = l.work.base) (work : s.readReg64 .x21 = l.work.base) (point : s.readReg64 .x22 = l.point)
    (message : a.Encoded s.mem) (domain : b.Encoded s.mem) :
    HeaderFacts l a b s (headerState s) := by
  have memory := header_memory s
  rw [work,msg,dst] at memory
  have packet := Packet.prepare v message domain
  rw [← memory] at packet
  rw [initialize_eq v message domain] at memory
  have scratch : l.addr .xmd = l.work.base + 1704#64 := rfl
  have output : l.addr .buffer = l.work.base + 8#64 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,packet,memory⟩
  all_goals
    simp (config := {decide := true}) [headerState,Arm64.State.setPC,Arm64.State.setMem,Arm64.State.readReg64,
      Arm64.State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,scratch,output] at *
  all_goals assumption

#print axioms header_memory
#print axioms header_ready

end Crypto.BlsHashToG2Point.ARM64
