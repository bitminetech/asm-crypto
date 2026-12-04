import Proofs.KzgBitReversal.X86ReverseLoop
import Proofs.ChaCha20.X86XorControl

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute below)
open Crypto.Poly1305.X86_64 (execute_append)

theorem compare_effect (s : Cpu) (a b : GPR) (live : s.ms = none) :
    step (compare a b) s = {s with
      flags := Flags.sub .q (s.regs.get a) (s.regs.get b) s.flags,
      rip := s.rip + 3#64} := by
  rw [compare, step_cmp_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q]

theorem paired_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 54#64) = true) :
    let out := execute paired s
    out.rip = (if (s.regs.get .r14).toNat < (s.regs.get .r15).toNat then s.rip + 5#64 else s.rip + 54#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  let mid := step (compare .r14 .r15) s
  have compared := compare_effect s .r14 .r15 live
  have running : mid.ms = none := by rw [show mid = _ from compared]; exact live
  have fallthrough : mid.rip + 2#64 = s.rip + 5#64 := by
    rw [show mid = _ from compared, BitVec.add_assoc]
    rfl
  have taken : mid.rip + 2#64 + 49 = s.rip + 54#64 := by rw [fallthrough, BitVec.add_assoc]; rfl
  have flags : Cc.ae.eval mid.flags = !(decide ((s.regs.get .r14).toNat < (s.regs.get .r15).toNat)) := by
    rw [show mid = _ from compared]
    change Bool.not (Cc.b.eval (Flags.sub .q (s.regs.get .r14) (s.regs.get .r15) s.flags)) = _
    rw [below]
  have serial : execute paired s = step ⟨.jcc .ae 49, 2⟩ mid := rfl
  rw [serial]
  dsimp only
  rw [step_jcc _ _ running (fun _ => by rwa [taken]), flags, taken, fallthrough]
  by_cases swaps : (s.regs.get .r14).toNat < (s.regs.get .r15).toNat <;>
    simp [swaps, Cpu.setRip, show mid = _ from compared, live]

def incrementIndex : Instr := ⟨.un .inc .q (.reg .r14), 3⟩

theorem increment_index (s : Cpu) (live : s.ms = none) :
    let out := step incrementIndex s
    out.regs = s.regs.set .r14 (s.regs.get .r14 + 1#64) ∧ out.rip = s.rip + 3#64 ∧
      out.mem = s.mem ∧ out.ms = none := by
  rw [incrementIndex, step_inc_reg _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.addResult, live]

theorem advance_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-86#64)) = true) :
    let out := execute advance s
    out.rip = (if (s.regs.get .r14 + 1#64).toNat < (s.regs.get .rbp).toNat
      then s.rip + (-86#64) else s.rip + 8#64) ∧
    out.regs = s.regs.set .r14 (s.regs.get .r14 + 1#64) ∧ out.mem = s.mem ∧ out.ms = none := by
  let mid := step incrementIndex s
  let checked := step (compare .r14 .rbp) mid
  obtain ⟨regs, pc, memory, active⟩ := increment_index s live
  have compared := compare_effect mid .r14 .rbp active
  have running : checked.ms = none := by rw [show checked = _ from compared]; exact active
  have fallthrough : checked.rip + 2#64 = s.rip + 8#64 := by
    rw [show checked = _ from compared, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have taken : checked.rip + 2#64 + (-94#64) = s.rip + (-86#64) := by
    rw [fallthrough, BitVec.add_assoc]
    rfl
  have flags : Cc.b.eval checked.flags = decide ((s.regs.get .r14 + 1#64).toNat < (s.regs.get .rbp).toNat) := by
    rw [show checked = _ from compared, below, regs]
    simp (config := {decide := true}) [Regs.get_set_ne]
  have serial : execute advance s = step ⟨.jcc .b (-94#64), 2⟩ checked := rfl
  rw [serial]
  dsimp only
  rw [step_jcc _ _ running (fun _ => by rwa [taken]), flags, taken, fallthrough]
  by_cases repeats : (s.regs.get .r14 + 1#64).toNat < (s.regs.get .rbp).toNat <;>
    simp [repeats, Cpu.setRip, show checked = _ from compared, regs, memory, active]
  all_goals exact ⟨regs, memory, active⟩

end Crypto.KzgBitReversal.X86_64
