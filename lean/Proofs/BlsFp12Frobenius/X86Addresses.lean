import Proofs.BlsFp12Frobenius.X86Entry

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute relative fromReg)

def positionAddr (base : Val) (i : Fin 6) := positions base + BitVec.ofNat 64 (4*i.val)

structure IndexContents (base : Val) (s : Cpu) (i : Fin 6) : Prop where
  offset : load16 s.mem (positionAddr base i) = BitVec.ofNat 16 (96*i.val)
  degree : load16 s.mem (positionAddr base i + 2#64) = BitVec.ofNat 16 (Crypto.BlsFp12Frobenius.degree i).val

structure Addressed (base : Val) (initial before current : Cpu) (i : Fin 6) : Prop where
  pointers : Pointers base initial current i.val
  copyFrom : current.regs.get .rcx = laneAddr (input initial) i
  copyTo : current.regs.get .rdx = scratch initial
  offset : current.regs.get .r14 = BitVec.ofNat 64 (96*i.val)
  degree : current.regs.get .r15 = BitVec.ofNat 64 (Crypto.BlsFp12Frobenius.degree i).val
  pc : current.rip = base + 60#64
  mem : current.mem = before.mem
  live : current.ms = none

private theorem scaled_index (i : Fin 6) :
    BitVec.ofNat 64 i.val * 4#64 = BitVec.ofNat 64 (4*i.val) := by
  fin_cases i <;> decide +kernel

private theorem lane_offset_width (i : Fin 6) :
    (BitVec.ofNat 16 (96*i.val)).setWidth 64 = BitVec.ofNat 64 (96*i.val) := by
  fin_cases i <;> decide +kernel

private theorem degree_width (i : Fin 6) :
    (BitVec.ofNat 16 (degree i).val).setWidth 64 = BitVec.ofNat 64 (degree i).val := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem addressing {base : Val} {initial s : Cpu} (i : Fin 6) (p : Pointers base initial s i.val)
    (pc : s.rip = base + 30#64) (running : s.ms = none) (index : IndexContents base s i) :
    Addressed base initial s (execute addresses s) i := by
  let looked := { s with regs := s.regs.set .rax (positions base), rip := base + 37#64 }
  let loaded := { looked with regs := looked.regs.set .r14 (BitVec.ofNat 64 (96*i.val)), rip := base + 42#64 }
  let degreeLoaded := { loaded with regs := loaded.regs.set .r15 (BitVec.ofNat 64 (degree i).val), rip := base + 48#64 }
  have tableDelta : 37#64 + BitVec.ofInt 64 (x86PositionsDelta - 37) =
      BitVec.ofInt 64 x86PositionsDelta := by decide +kernel
  have lea : step ⟨.lea .q .rax (relative (BitVec.ofInt 64 (x86PositionsDelta - 37))), 7⟩ s = looked := by
    simp [X86.step, Cpu.stopped, running, Cpu.setRip, Cpu.setReg, relative, Ea.addr, Ea.offset, positions,
      looked, pc, BitVec.add_assoc, tableDelta]
  have addr1 : (indexOperand 0).addr looked (looked.rip + 5#64) = positionAddr base i := by
    simp (config := {decide := true}) [indexOperand, Ea.addr, Ea.offset, Scale.toVal, looked, positionAddr,
      Regs.get_set_same, Regs.get_set_ne, p.index, scaled_index, BitVec.add_comm]
  have addr2 : (indexOperand 2).addr loaded (loaded.rip + 6#64) = positionAddr base i + 2#64 := by
    simp (config := {decide := true}) [indexOperand, Ea.addr, Ea.offset, Scale.toVal, loaded, looked, positionAddr,
      Regs.get_set_same, Regs.get_set_ne, p.index, scaled_index, BitVec.add_assoc, BitVec.add_comm]
  have first : step positionLoad looked = loaded := by
    rw [position_load_step looked running, addr1]
    change {looked with
      regs := looked.regs.set .r14 ((load16 s.mem (positionAddr base i)).setWidth 64)
      rip := looked.rip + 5#64} = _
    simp [index.offset, lane_offset_width, loaded, looked, BitVec.add_assoc]
  have second : step degreeLoad loaded = degreeLoaded := by
    rw [degree_load_step loaded running, addr2]
    change {loaded with
      regs := loaded.regs.set .r15 ((load16 s.mem (positionAddr base i + 2#64)).setWidth 64)
      rip := loaded.rip + 6#64} = _
    simp [index.degree, degree_width, degreeLoaded, loaded, BitVec.add_assoc]
  change Addressed base initial s
    (step ⟨.lea .q .rdx (fromReg .rsp), 4⟩
      (step ⟨.lea .q .rcx (fromReg .r8), 3⟩
        (step ⟨.lea .q .r8 {base := some .rbp, index := some .r14}, 5⟩
          (step degreeLoad (step positionLoad (step ⟨.lea .q .rax (relative (BitVec.ofInt 64 (x86PositionsDelta - 37))), 7⟩ s)))))) i
  rw [lea, first, second]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [X86.step, Cpu.stopped, running, Cpu.setRip, Cpu.setReg, fromReg, Ea.addr, Ea.offset,
      Scale.toVal, degreeLoaded, loaded, looked, Regs.get_set_same, Regs.get_set_ne, p.dst, p.src, p.factor,
      p.index, p.stack, laneAddr, BitVec.add_assoc, BitVec.add_comm]
  bv_omega

end Crypto.BlsFp12Frobenius.X86_64
