import Proofs.BlsG1Neg.X86Staged

namespace Crypto.BlsG1Neg.X86Profiles
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers q_trunc)
open Crypto.Poly1305.X86_64 (execute_append)

def pushed (s : Cpu) : Cpu := saveSlots.foldl saveRegister s

def entered (s : Cpu) : Cpu :=
  let frame := pushed s
  {frame with
    regs := ((frame.regs.set .rsp (frame.regs.get .rsp - 56#64)).set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)
    flags := Flags.sub .q (frame.regs.get .rsp) 56#64 frame.flags
    rip := s.rip + 20#64}

private theorem pushed_live (s : Cpu) : (pushed s).ms = s.ms := by
  rfl

private theorem pushed_register (s : Cpu) (r : GPR) (other : r ≠ .rsp) :
    (pushed s).regs.get r = s.regs.get r := by
  have push (items : List (GPR × Nat)) (initial : Cpu) :
      (items.foldl saveRegister initial).regs.get r = initial.regs.get r := by
    induction items generalizing initial with
    | nil => rfl
    | cons slot tail ih =>
      rw [List.foldl_cons, ih]
      exact Regs.get_set_ne _ _ _ _ (Ne.symm other)
  exact push _ _

private theorem pushed_pc (s : Cpu) : (pushed s).rip = s.rip + 10#64 := by
  simp [pushed, saveSlots, saveRegister, BitVec.add_assoc]

private theorem move_effect (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (Crypto.BlsG1Neg.X86_64.move dst src) s =
      {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64} := by
  unfold Crypto.BlsG1Neg.X86_64.move
  rw [step_mov_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q]

theorem entry_effect (s : Cpu) (live : s.ms = none) : execute entry s = entered s := by
  let frame := pushed s
  have active : frame.ms = none := (pushed_live s).trans live
  unfold entry
  simp only [execute, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change step _ (step _ (step _ (X86.run (saveSlots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩)) s))) = _
  rw [run_save_registers _ _ live]
  change step _ (step _ (step _ frame)) = _
  rw [step_sub_reg_imm _ _ _ active, Value.writeView_q, q_trunc]
  rw [move_effect _ .rbx .rdi (by exact active), move_effect _ .rbp .rsi (by exact active)]
  simp (config := {decide := true}) [entered, frame, Cpu.getReg, Flags.subResult, q_trunc,
    pushed_register, pushed_pc, Regs.get_set_ne, BitVec.add_assoc]

theorem entry_public (s : Cpu) :
    (entered s).regs.get .rbx = s.regs.get .rdi ∧
    (entered s).regs.get .rbp = s.regs.get .rsi ∧
    (entered s).regs.get .rsp = s.regs.get .rsp - 104#64 ∧
    (entered s).rip = s.rip + 20#64 ∧ (entered s).ms = s.ms := by
  simp (config := {decide := true}) [entered, pushed, saveSlots, saveRegister,
    Regs.get_set_same, Regs.get_set_ne, BitVec.sub_sub]

#print axioms entry_public
#print axioms entry_effect
end Crypto.BlsG1Neg.X86Profiles
