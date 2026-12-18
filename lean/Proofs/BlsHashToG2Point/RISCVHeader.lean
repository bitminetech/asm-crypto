import Proofs.BlsHashToG2Point.RISCVCode
import Proofs.BlsXmd.RISCVProgram
import Proofs.Poly1305.RISCV64TraceFlow
import Proofs.BlsFp2Sgn0.RISCVExecute

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (li add sd ld ins lift)

def header : List Op :=
  [li 5 256 4, sd 5 19 0, li 5 280 4, sd 5 19 8,
    ld 5 10 16, ld 6 11 16, ins (.add 5 5 6) 2,
    add 5 5 696, add 13 19 1704, sd 5 13 0, add 14 19 8]

theorem header_shape : (code.drop 16).take 11 = header.map Crypto.AES128CTR.RISCV64.Op.core := by
  decide +kernel

def headerState (s : CPU) : CPU :=
  let w := s.reg 19#5
  let m := (s.mem.write64 w 256).write64 (w+8) 280
  let a := m.read64 (s.reg 10#5 + 16)
  let b := m.read64 (s.reg 11#5 + 16)
  let n := a + b + 696
  let u := (((s.put 5 256).put 5 280).put 5 a).put 6 b
  let t := (((u.put 5 (a+b)).put 5 n).put 13 (w+1704)).put 14 (w+8)
  {t.write (m.write64 (w+1704) n) with pc := s.pc+42}

def headerEvents (s : CPU) : List (List Access) :=
  let w := s.reg 19#5
  [[.fetch s.pc 4],[.fetch (s.pc+4) 4,.write w .double],
   [.fetch (s.pc+8) 4],[.fetch (s.pc+12) 4,.write (w+8) .double],
   [.fetch (s.pc+16) 4,.read (s.reg 10#5+16) .double],
   [.fetch (s.pc+20) 4,.read (s.reg 11#5+16) .double],[.fetch (s.pc+24) 2],
   [.fetch (s.pc+26) 4],[.fetch (s.pc+30) 4],
   [.fetch (s.pc+34) 4,.write (w+1704) .double],[.fetch (s.pc+38) 4]]

theorem header_step (s : CPU) : execute header s = headerState s := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) [execute,headerState,header,sd,ld,add,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.store,Width.load,zero,BitVec.add_assoc]
  all_goals simp [CPU.advance,CPU.put,CPU.write,BitVec.add_assoc]

theorem header_events (s : CPU) : observations header s = headerEvents s := by
  simp (config := {decide := true}) [observations,headerEvents,header,sd,ld,add,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

#print axioms header_shape
#print axioms header_step
#print axioms header_events

end Crypto.BlsHashToG2Point.RISCV64
