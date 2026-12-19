import Proofs.BlsMillerLoop.X86Arguments
import Proofs.BlsMillerLoop.Counters

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (read64_write64)

def counter (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp)

theorem decrement (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .sub .q (.mem {base := some .rsp}) (.imm 1#64),5⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get .rsp) (counter s - 1#64)
              flags := Flags.sub .q (counter s) 1#64 s.flags
              rip := s.rip + 5#64} := by
  rw [X86.step]
  simp (config := {decide := true}) [Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,
    Cpu.setRip,Cpu.setFlags,Ea.addr,Ea.offset,Flags.subResult,counter]

theorem bumped (s : Cpu) (live : s.ms = none) :
    let u := execute bump s
    u.regs.get .r15 = s.regs.get .r15 + 576#64 ∧
      u.mem = s.mem.writeSize .q (s.regs.get .rsp) (counter s - 1#64) ∧
      u.flags.zf = (counter s - 1#64 == 0#64) ∧ u.rip = s.rip + 12#64 ∧
      u.regs.get .rsp = s.regs.get .rsp ∧ u.ms = none ∧
      ∀ r, r ≠ .r15 → u.regs.get r = s.regs.get r := by
  simp only [bump,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_reg_op .q .r15 false (.imm 576#64) live rfl,decrement _ (by exact live)]
  simp (config := {decide := true}) [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Regs.get_set_ne,
    live,BitVec.add_assoc,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Flags.addResult,counter]
  intro r hr
  simp [Regs.get_set_ne,Ne.symm hr]

theorem next_row {s : Cpu} {b : Buffers} {i : Nat} (v : b.Valid) (hi : i < b.count)
    (row : s.regs.get .r15 = b.row i) (left : counter s = BitVec.ofNat 64 (b.count - i))
    (live : s.ms = none) :
    let u := execute bump s
    u.regs.get .r15 = b.row (i+1) ∧ counter u = BitVec.ofNat 64 (b.count - (i+1)) ∧
      (u.flags.zf = true ↔ i+1 = b.count) := by
  obtain ⟨p,mem,z,_,sp,_⟩ := bumped s live
  dsimp only
  rw [p,row,b.row_next,z,left,beq_iff_eq,remaining_zero_iff v hi]
  refine ⟨rfl,?_,Iff.rfl⟩
  rw [counter,sp,mem,read64_write64,left,remaining_decrement hi]

#print axioms decrement
#print axioms bumped
#print axioms next_row

end Crypto.BlsMillerLoop.X86_64
