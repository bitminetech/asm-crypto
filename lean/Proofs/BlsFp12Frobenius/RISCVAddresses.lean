import Proofs.BlsFp12Frobenius.RISCVEntry

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_zero reg_advance memory_advance memory_put)

def positionAddr (base : Addr) (i : Fin 6) := positions base + BitVec.ofNat 64 (4*i.val)

structure IndexContents (base : Addr) (s : CPU) (i : Fin 6) : Prop where
  offset : s.mem.read16 (positionAddr base i) = BitVec.ofNat 16 (96*i.val)
  degree : s.mem.read16 (positionAddr base i + 2#64) = BitVec.ofNat 16 (Crypto.BlsFp12Frobenius.degree i).val

structure Addressed (base : Addr) (initial before current : CPU) (i : Fin 6) : Prop where
  pointers : Pointers base initial current i.val
  source : current.reg 6#5 = laneAddr (input initial) i
  offset : current.reg 21#5 = BitVec.ofNat 64 (96*i.val)
  degree : current.reg 22#5 = BitVec.ofNat 64 (Crypto.BlsFp12Frobenius.degree i).val
  pc : current.pc = base + 68#64
  mem : current.mem = before.mem

private theorem index_scale (i : Fin 6) : BitVec.ofNat 64 i.val <<< 2 = BitVec.ofNat 64 (4*i.val) := by
  fin_cases i <;> decide +kernel

private theorem offset_extend (i : Fin 6) :
    (BitVec.ofNat 16 (96*i.val)).zeroExtend 64 = BitVec.ofNat 64 (96*i.val) := by
  fin_cases i <;> decide +kernel

private theorem degree_extend (i : Fin 6) :
    (BitVec.ofNat 16 (degree i).val).zeroExtend 64 = BitVec.ofNat 64 (degree i).val := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem addressing {base : Addr} {initial s : CPU} (i : Fin 6) (p : Pointers base initial s i.val)
    (pc : s.pc = base + 42#64) (contents : IndexContents base s i) :
    Addressed base initial s (run addresses s) i := by
  have t : 42#64 + (0x6000#64 + 950#64) = BitVec.ofInt 64 riscvPositionsDelta := by decide +kernel
  have left := contents.offset
  have right := contents.degree
  simp [positionAddr, positions, riscvPositionsDelta, BitVec.add_assoc] at left right
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [run, addresses, scalarOp, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_zero, reg_advance,
      memory_advance, memory_put, p.result, p.input, p.table, p.count, p.work,
      pc, t, index_scale, positionAddr, positions, left, right, offset_extend,
      degree_extend, laneAddr, BitVec.add_assoc]

end Crypto.BlsFp12Frobenius.RISCV64
