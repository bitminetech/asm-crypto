import Proofs.BlsFp12Frobenius.X86Invocation
import Proofs.BlsFp12Frobenius.X86Fragments

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (branch_run)

private theorem scale_degree (i : Fin 6) :
    (Value.imulPair .q (BitVec.ofNat 64 (degree i).val) 96).1 =
      BitVec.ofNat 64 (96 * (degree i).val) := by
  fin_cases i <;> decide +kernel

theorem prepare_negate (s : Cpu) (live : s.ms = none) :
    let out := execute readyNegate s
    out.regs.get .rsi = s.regs.get .rsp + 48#64 ∧
    out.regs.get .rdi = s.regs.get .rbp + s.regs.get .r14 + 48#64 ∧
    out.rip = s.rip + 10#64 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [readyNegate, execute, X86.step, Cpu.stopped, live, Ea.addr, Ea.offset,
    fromReg, Scale.toVal, Cpu.setReg, Cpu.setRip, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, BitVec.add_comm]
  all_goals bv_omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
theorem prepare_multiply (s : Cpu) (i : Fin 6) (live : s.ms = none)
    (power : s.regs.get .r15 = BitVec.ofNat 64 (degree i).val)
    (offset : s.regs.get .r14 = BitVec.ofNat 64 (96 * i.val)) :
    let out := execute readyMultiply s
    out.regs.get .rdx = laneAddr (s.regs.get .rbx) i ∧
    out.regs.get .rdi = s.regs.get .rsp ∧
    out.regs.get .rsi = laneAddr (s.regs.get .r12) (degree i) ∧
    out.rip = s.rip + 15#64 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp := by
  dsimp only
  simp only [readyMultiply, execute, List.foldl_cons, List.foldl_nil, scale]
  rw [step_imulr .q .rsi (.reg .r15) (some 96) live (by decide) rfl]
  dsimp only
  rw [step_add_reg_reg .q .rsi .r12 (by exact live)]
  rw [step_lea .q .rdx {base := some .rbx, index := some .r14} (by exact live) rfl]
  rw [step_lea .q .rdi (fromReg .rsp) (by exact live) rfl]
  simp (config := {decide := true}) [Cpu.readOperand, Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.addResult,
    Ea.offset, fromReg, Scale.toVal, Regs.get_set_same, Regs.get_set_ne, power, offset, scale_degree,
    laneAddr, BitVec.add_assoc, BitVec.add_comm, live]
  constructor
  · exact (congrArg (fun factor : Val => s.regs.get .r12 + factor) (scale_degree i)).trans
      (BitVec.add_comm _ _)
  · bv_omega

def callState (s : Cpu) (target resume : Val) : Cpu := { s with
  regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
  mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) resume
  rip := target }

theorem call_negate (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = base + 154#64)
    (valid : canonical (negateSite base) = true) :
    step callNegate s = callState s (negateSite base) (base + 159#64) := by
  have delta : 159#64 + BitVec.ofInt 64 (negDelta - x86NegateOffset - 5) = BitVec.ofInt 64 negDelta := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel
  have back : s.rip + 5#64 = base + 159#64 := by rw [pc, BitVec.add_assoc]; rfl
  have target : s.rip + 5#64 + BitVec.ofInt 64 (negDelta - x86NegateOffset - 5) = negateSite base := by
    rw [back, BitVec.add_assoc, delta]; rfl
  have good := target.symm ▸ valid
  rw [callNegate, step_call_rel _ live good, callState, target, back]
  rfl

theorem call_multiply (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = base + 174#64)
    (valid : canonical (multiplySite base) = true) :
    step callMultiply s = callState s (multiplySite base) (base + 179#64) := by
  have delta : 179#64 + BitVec.ofInt 64 (x86MultiplyDelta - x86MultiplyOffset - 5) = BitVec.ofInt 64 x86MultiplyDelta :=
    by decide +kernel
  have back : s.rip + 5#64 = base + 179#64 := by rw [pc, BitVec.add_assoc]; rfl
  have target : s.rip + 5#64 + BitVec.ofInt 64 (x86MultiplyDelta - x86MultiplyOffset - 5) = multiplySite base := by
    rw [back, BitVec.add_assoc, delta]; rfl
  have good := target.symm ▸ valid
  rw [callMultiply, step_call_rel _ live good, callState, target, back]
  rfl

private theorem increment_counter (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩ s = {s with
      regs := s.regs.set .r13 (s.regs.get .r13 + 1#64)
      flags := Flags.add .q (s.regs.get .r13) 1#64 s.flags
      rip := s.rip + 4#64 } := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, wellFormed2, Operand.isMem, Value.trunc_q, Flags.addResult, Value.writeView_q]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem counted (base : Val) (s : Cpu) (i : Fin 6) (pc : s.rip = base + 179#64)
    (live : s.ms = none) (index : s.regs.get .r13 = BitVec.ofNat 64 i.val)
    (valid : canonical (base + 30#64) = true) :
    let out := execute count s
    out.rip = (if i.val = 5 then base + 193#64 else base + 30#64) ∧
    out.regs = s.regs.set .r13 (BitVec.ofNat 64 (i.val + 1)) ∧ out.mem = s.mem ∧ out.ms = none := by
  let j := {s with
      regs := s.regs.set .r13 (s.regs.get .r13 + 1#64)
      flags := Flags.add .q (s.regs.get .r13) 1#64 s.flags
      rip := s.rip + 4#64 }
  let tested := {j with
    flags := Flags.sub .q (j.regs.get .r13) 6#64 j.flags
    rip := j.rip + 4#64 }
  have compare : step ⟨.bin .cmp .q (.reg .r13) (.imm 6), 4⟩ j = tested := by
    rw [step_cmp_reg_imm _ _ _ (show j.ms = none from live)]
    simp [tested, Cpu.getReg, Value.trunc_q]
  have fallthrough : tested.rip + 6#64 = base + 193#64 := by
    change s.rip + 4#64 + 4#64 + 6#64 = _
    rw [pc]
    bv_omega
  have target : tested.rip + 6#64 + (-163 : Val) = base + 30#64 := by
    rw [fallthrough]
    bv_omega
  have now : j.regs.get .r13 = BitVec.ofNat 64 (i.val + 1) := by
    simp [j, Regs.get_set_same, index, BitVec.ofNat_add]
  have decision : Cc.b.eval tested.flags = decide (i.val ≠ 5) := by
    change Cc.b.eval (Flags.sub .q (j.regs.get .r13) 6#64 j.flags) = _
    rw [Crypto.ChaCha20.X86_64.below, now]
    fin_cases i <;> decide +kernel
  dsimp only
  simp only [count, execute, List.foldl_cons, List.foldl_nil]
  rw [show step ⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩ s = j from increment_counter s live, compare,
    branch_run tested .b 6 (-163) live (by rwa [target]), decision, target, fallthrough]
  by_cases last : i.val = 5 <;> simp [last, j, tested, index, BitVec.ofNat_add, live]

end Crypto.BlsFp12Frobenius.X86_64
