import Proofs.BlsFp12CyclotomicPow.RISCVFragments

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction Branch Width reg_put reg_zero)

def execute (code : List Op) (s : CPU) : CPU :=
  code.foldl (fun state op => op.step state) s

theorem execute_append (xs ys : List Op) (s : CPU) : execute (xs ++ ys) s = execute ys (execute xs s) :=
  List.foldl_append

@[simp] theorem scalar_step (s : CPU) (op : Crypto.RISCV64.Op) (bytes : Nat) :
    (scalar op bytes).step s = (Instruction.mk op bytes).step s := rfl

private theorem decrement_eq (w : Addr) : w + (-1#64) = w - 1#64 := by bv_omega

private theorem dec_zero (w : Addr) : (w + (-1#64) = 0#64) ↔ w = 1#64 := by
  bv_omega

@[local simp] theorem reg_write (s : CPU) (r : Crypto.RISCV64.Reg) (mem : Arm64.Memory) :
    (s.write mem).reg r = s.reg r := rfl

@[local simp] theorem mem_put (s : CPU) (r : Crypto.RISCV64.Reg) (value : Addr) :
    (s.put r value).mem = s.mem := rfl

@[local simp] theorem pc_put (s : CPU) (r : Crypto.RISCV64.Reg) (value : Addr) :
    (s.put r value).pc = s.pc := rfl

@[local simp] theorem pc_write (s : CPU) (mem : Arm64.Memory) : (s.write mem).pc = s.pc := rfl

attribute [local irreducible] Arm64.Memory.write64 Arm64.Memory.read64

theorem copy_linear (s : CPU) :
    let out := execute (copyCycle.take 5) s
    out.mem = s.mem.write64 (s.reg 30) (s.mem.read64 (s.reg 29)) ∧
    out.reg 29 = s.reg 29 + 8#64 ∧ out.reg 30 = s.reg 30 + 8#64 ∧
    out.reg 7 = s.reg 7 + (-1#64) ∧ out.pc = s.pc + 14#64 := by
  simp (config := {decide := true}) [copyCycle, execute, Instruction.step, Width.load, Width.store, BitVec.add_assoc]

theorem zero_linear (s : CPU) :
    let out := execute (zeroCycle.take 3) s
    out.mem = s.mem.write64 (s.reg 30) 0#64 ∧
    out.reg 30 = s.reg 30 + 8#64 ∧
    out.reg 7 = s.reg 7 + (-1#64) ∧ out.pc = s.pc + 8#64 := by
  simp (config := {decide := true}) [zeroCycle, execute, Instruction.step, Width.store, BitVec.add_assoc, show s.reg 0#5 = 0#64 from reg_zero s]

theorem branch_nomem (s : CPU) (disp : Addr) :
    (scalar (.branch .ne 7 0 disp) 4).step s =
      if s.reg 7 = 0#64 then s.advance 4 else { s with pc := s.pc + disp } := by
  simp [scalar_step, Instruction.step, Branch.taken, show s.reg 0#5 = 0#64 from reg_zero s]

private theorem complete_cycle (initial mid : CPU) (width : Nat)
    (counter : mid.reg 7 = initial.reg 7 + (-1#64))
    (pc : mid.pc = initial.pc + BitVec.ofNat 64 width) :
    let out := (scalar (.branch .ne 7 0 (-(BitVec.ofNat 64 width))) 4).step mid
    out.mem = mid.mem ∧ (∀ r, out.reg r = mid.reg r) ∧
      out.pc = (if initial.reg 7 = 1#64 then initial.pc + BitVec.ofNat 64 (width + 4)
        else initial.pc) := by
  simp only [branch_nomem, counter, dec_zero]
  split
  · refine ⟨rfl, fun _ => rfl, ?_⟩
    change mid.pc + 4#64 = _
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  · refine ⟨rfl, fun _ => rfl, ?_⟩
    change mid.pc + -(BitVec.ofNat 64 width) = _
    rw [pc]
    bv_omega

theorem copy_cycle (s : CPU) :
    let out := execute copyCycle s
    out.mem = s.mem.write64 (s.reg 30) (s.mem.read64 (s.reg 29)) ∧
    out.reg 29 = s.reg 29 + 8#64 ∧ out.reg 30 = s.reg 30 + 8#64 ∧
    out.reg 7 = s.reg 7 - 1#64 ∧
    out.pc = (if s.reg 7 = 1#64 then s.pc + 18#64 else s.pc) := by
  let mid := execute (copyCycle.take 5) s
  have h := copy_linear s
  have steps : execute copyCycle s = (scalar (.branch .ne 7 0 (-14#64)) 4).step mid := by
    change execute ((copyCycle.take 5) ++ [_]) s = _
    rw [execute_append]
    rfl
  rw [steps]
  obtain ⟨mem, regs, pc⟩ := complete_cycle s mid 14 h.2.2.2.1 h.2.2.2.2
  exact ⟨mem.trans h.1, (regs 29).trans h.2.1, (regs 30).trans h.2.2.1,
    (regs 7).trans (h.2.2.2.1.trans (decrement_eq _)), pc⟩

theorem zero_cycle (s : CPU) :
    let out := execute zeroCycle s
    out.mem = s.mem.write64 (s.reg 30) 0#64 ∧
    out.reg 30 = s.reg 30 + 8#64 ∧
    out.reg 7 = s.reg 7 - 1#64 ∧
    out.pc = (if s.reg 7 = 1#64 then s.pc + 12#64 else s.pc) := by
  let mid := execute (zeroCycle.take 3) s
  have h := zero_linear s
  have steps : execute zeroCycle s = (scalar (.branch .ne 7 0 (-8#64)) 4).step mid := by
    change execute ((zeroCycle.take 3) ++ [_]) s = _
    rw [execute_append]
    rfl
  rw [steps]
  obtain ⟨mem, regs, pc⟩ := complete_cycle s mid 8 h.2.2.1 h.2.2.2
  exact ⟨mem.trans h.1, (regs 30).trans h.2.1, (regs 7).trans (h.2.2.1.trans (decrement_eq _)), pc⟩

end Crypto.BlsFp12CyclotomicPow.RISCV64
