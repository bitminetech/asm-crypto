import Proofs.Poly1305.X86Fragments
import Proofs.Poly1305.Composition

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

def statusMove (code : Word) : Instr := ⟨.mov .d (.reg .rax) (.imm code), 5⟩
def textCountLoad : Instr := ⟨.mov .q (.reg .r15) (.mem (fromReg .r12 16#64)), 5⟩
def outputCapacityLoad : Instr := ⟨.mov .q (.reg .rcx) (.mem (fromReg .r14 0#64)), 3⟩
def subtractSmall (r : GPR) (k : Word) : Instr := ⟨.bin .sub .q (.reg r) (.imm k), 4⟩
def jumpBelow (displacement : Word) : Instr := ⟨.jcc .b displacement, 6⟩

def sealCapacity : List Instr :=
  [statusMove 1#64, textCountLoad, outputCapacityLoad, subtractSmall .rcx 40#64, jumpBelow 0x131#64]
def openTagLength : List Instr :=
  [statusMove 6#64, textCountLoad, subtractSmall .r15 16#64, jumpBelow 0x153#64]
def openCapacity : List Instr :=
  [statusMove 1#64, outputCapacityLoad, subtractSmall .rcx 24#64, jumpBelow 0x141#64]
def capacityAgainstCount (displacement : Word) : List Instr :=
  [⟨.bin .cmp .q (.reg .rcx) (.reg .r15), 3⟩, jumpBelow displacement]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem gates_checked :
    checkFragment encryptInstructions 0x20 sealCapacity = true ∧
    checkFragment encryptInstructions 0x37 (capacityAgainstCount 0x128#64) = true ∧
    checkFragment decryptInstructions 0x20 openTagLength = true ∧
    checkFragment decryptInstructions 0x34 openCapacity = true ∧
    checkFragment decryptInstructions 0x46 (capacityAgainstCount 0x138#64) = true := by decide +kernel

def textLength (s : Cpu) : Word := s.mem.readSize .q (s.regs.get .r12 + 16#64)
def outputCapacity (s : Cpu) : Word := s.mem.readSize .q (s.regs.get .r14)

private def withStatus (s : Cpu) (value : Word) : Cpu :=
  { s with regs := s.regs.set .rax value, rip := s.rip + 5#64 }

private theorem set_status (s : Cpu) (code : Word) (fit : Value.trunc .d code = code) (live : s.ms = none) :
    step (statusMove code) s = withStatus s code := by
  rw [statusMove, step_mov_reg_imm _ _ _ live, fit]
  simp [withStatus, Value.writeView, fit]

private def withTextCount (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .r15 (textLength s), rip := s.rip + 5#64 }

private theorem load_count (s : Cpu) (live : s.ms = none) : step textCountLoad s = withTextCount s := by
  rw [textCountLoad, step_mov_reg_mem _ _ _ live rfl]
  simp [withTextCount, textLength, Value.writeView, Value.trunc_q, Ea.addr, Ea.offset, fromReg, BitVec.add_comm]

private def withCapacity (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rcx (outputCapacity s), rip := s.rip + 3#64 }

private theorem load_capacity (s : Cpu) (live : s.ms = none) : step outputCapacityLoad s = withCapacity s := by
  rw [outputCapacityLoad, step_mov_reg_mem _ _ _ live rfl]
  simp [withCapacity, outputCapacity, Value.writeView, Value.trunc_q, Ea.addr, Ea.offset, fromReg]

private theorem sub_branch (s : Cpu) (reg : GPR) (min d : Word) (live : s.ms = none)
    (target : canonical (s.rip + (10#64 + d)) = true) :
    let out := step (jumpBelow d) (step (subtractSmall reg min) s)
    out.rip = s.rip + (if (s.regs.get reg).toNat < min.toNat then 10#64 + d else 10#64) ∧
      out.regs = s.regs.set reg (s.regs.get reg - min) ∧ out.mem = s.mem ∧ out.ms = none := by
  dsimp only [subtractSmall, jumpBelow]
  rw [step_sub_reg_imm _ _ _ live]
  have offsets : 4#64 + (6#64 + d) = 10#64 + d := by rw [← BitVec.add_assoc]; rfl
  rw [step_jcc _ _ (by exact live) (fun _ => by simpa [BitVec.add_assoc, offsets] using target)]
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Value.uval, Value.trunc_q, Value.writeView_q, Cpu.getReg,
    BitVec.add_assoc, offsets]
  all_goals split <;> simp_all [BitVec.add_assoc, offsets]

theorem open_tag_length_effect (s : Cpu) (running : s.ms = none) (target : canonical (s.rip + 359#64) = true) :
    let out := execute openTagLength s
    out.rip = s.rip + (if (textLength s).toNat < 16 then 359#64 else 20#64) ∧
      out.regs = (s.regs.set .rax 6#64).set .r15 (textLength s - 16#64) ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [openTagLength, execute, List.foldl_cons, List.foldl_nil, set_status s 6#64 (by decide) running]
  rw [load_count (withStatus s 6#64) (by exact running)]
  have proof := sub_branch (withTextCount (withStatus s 6#64)) .r15 16#64 0x153#64 running
    (by simpa [withTextCount, withStatus, BitVec.add_assoc] using target)
  by_cases short : (textLength s).toNat < 16 <;> dsimp [textLength] at short <;>
    simpa [withTextCount, withStatus, textLength, Regs.get_set_ne, BitVec.add_assoc, short] using proof

theorem open_capacity_effect (s : Cpu) (running : s.ms = none) (target : canonical (s.rip + 339#64) = true) :
    let out := execute openCapacity s
    out.rip = s.rip + (if (outputCapacity s).toNat < 24 then 339#64 else 18#64) ∧
      out.regs = (s.regs.set .rax 1#64).set .rcx (outputCapacity s - 24#64) ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [openCapacity, execute, List.foldl_cons, List.foldl_nil, set_status s 1#64 (by decide) running]
  rw [load_capacity (withStatus s 1#64) (by exact running)]
  have proof := sub_branch (withCapacity (withStatus s 1#64)) .rcx 24#64 0x141#64 running
    (by simpa [withCapacity, withStatus, BitVec.add_assoc] using target)
  by_cases cap : (outputCapacity s).toNat < 24 <;> dsimp [outputCapacity] at cap <;>
    simpa [withCapacity, withStatus, outputCapacity, Regs.get_set_ne, BitVec.add_assoc, cap] using proof

theorem seal_capacity_effect (s : Cpu) (running : s.ms = none) (target : canonical (s.rip + 328#64) = true) :
    let out := execute sealCapacity s
    out.rip = s.rip + (if (outputCapacity s).toNat < 40 then 328#64 else 23#64) ∧
      out.regs = ((s.regs.set .rax 1#64).set .r15 (textLength s)).set .rcx (outputCapacity s - 40#64) ∧
      out.mem = s.mem ∧ out.ms = none := by
  simp only [sealCapacity, execute, List.foldl_cons, List.foldl_nil, set_status s 1#64 (by decide) running]
  rw [load_count (withStatus s 1#64) (by exact running),
    load_capacity (withTextCount (withStatus s 1#64)) (by exact running)]
  have proof := sub_branch (withCapacity (withTextCount (withStatus s 1#64))) .rcx 40#64 0x131#64 running
    (by simpa [withCapacity, withTextCount, withStatus, BitVec.add_assoc] using target)
  by_cases cap : (outputCapacity s).toNat < 40 <;> dsimp [outputCapacity] at cap <;>
    simpa [withCapacity, withTextCount, withStatus, outputCapacity, textLength, Regs.get_set_ne,
      BitVec.add_assoc, cap] using proof

theorem capacity_against_count_effect (s : Cpu) (displacement : Word) (running : s.ms = none)
    (target : canonical (s.rip + (9#64 + displacement)) = true) :
    let out := execute (capacityAgainstCount displacement) s
    out.rip = s.rip + (if (s.regs.get .rcx).toNat < (s.regs.get .r15).toNat then 9#64 + displacement else 9#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [capacityAgainstCount, jumpBelow, execute, List.foldl_cons, List.foldl_nil]
  rw [step_cmp_reg_reg _ _ _ running]
  have offsets : 3#64 + (6#64 + displacement) = 9#64 + displacement := by rw [← BitVec.add_assoc]; rfl
  rw [step_jcc _ _ (by exact running) (fun _ => by simpa [BitVec.add_assoc, offsets] using target)]
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Cpu.getReg, BitVec.add_assoc, offsets]
  all_goals split <;> simp_all [BitVec.add_assoc, offsets]

end Crypto.Poly1305.X86_64
