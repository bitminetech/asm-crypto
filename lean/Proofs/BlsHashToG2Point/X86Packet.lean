import Proofs.BlsHashToG2Point.X86Code
import Proofs.BlsHashToG2Point.Packet
import Proofs.BlsHashToG2Point.X86Header

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.X86_64

open Crypto.Baseline (Address)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open X86 (Regs)

variable {l : Layout} {s : X86.Cpu} {a : Input l l.msg} {b : Input l l.dst}

structure HeaderFacts (l : Layout) (a : Input l l.msg) (b : Input l l.dst) (s t : X86.Cpu) : Prop where
  msg : t.regs.get .rdi = a.region.base
  dst : t.regs.get .rsi = b.region.base
  length : t.regs.get .rdx = l.work.base
  scratch : t.regs.get .rcx = l.addr .xmd
  output : t.regs.get .r8 = l.addr .buffer
  work : t.regs.get .rbx = l.work.base
  point : t.regs.get .rbp = l.point
  stack : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = s.rip + 43#64
  live : t.ms = s.ms
  direction : t.flags.df = s.flags.df
  packet : Packet l a b (byteView t.mem)
  memory : (byteView t.mem) = l.initialized (byteView s.mem)

theorem header_memory (s : X86.Cpu) :
    (byteView (headerState s).mem) = writeHeader (byteView s.mem) (s.regs.get .rbx) (s.regs.get .rdi) (s.regs.get .rsi) := by
  simp only [headerState,byteView_write64,byteView_read64]
  rfl

theorem header_ready (v : l.Valid)
    (msg : s.regs.get .rdi = a.region.base) (dst : s.regs.get .rsi = b.region.base)
    (len : s.regs.get .rdx = l.work.base) (work : s.regs.get .rbx = l.work.base) (point : s.regs.get .rbp = l.point)
    (message : a.Encoded (byteView s.mem)) (domain : b.Encoded (byteView s.mem)) :
    HeaderFacts l a b s (headerState s) := by
  have memory := header_memory s
  rw [work,msg,dst] at memory
  have packet := Packet.prepare v message domain
  rw [← memory] at packet
  rw [initialize_eq v message domain] at memory
  have scratch : l.addr .xmd = l.work.base + 1704#64 := rfl
  have output : l.addr .buffer = l.work.base + 8#64 := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,packet,memory⟩
  all_goals
    simp (config := {decide := true}) [headerState,Regs.get_set_ne,X86.Flags.add,X86.Flags.fromResult,scratch,output] at *
  all_goals assumption

#print axioms header_memory
#print axioms header_ready

end Crypto.BlsHashToG2Point.X86_64
