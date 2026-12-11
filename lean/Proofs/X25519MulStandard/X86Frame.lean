import Proofs.X25519MulStandard.X86Trace
import Proofs.X86_64.PlatformFrame
import Proofs.AES128CTR.X86SboxRegisters

namespace Crypto.X25519.Mul.Standard.X86_64


open X86 Crypto.Baseline
open Crypto.X86_64 (platformState scalar_platform_frame savedReg)
open Crypto.Poly1305.X86_64 (Replay LocalForm)
open Crypto.ChaCha20.X86_64 (execute)

def keeps (r : GPR) (i : Instr) : Bool :=
  match i.op with
  | .bin .add .q (.reg d false) src | .bin .sub .q (.reg d false) src
  | .bin .adc .q (.reg d false) src | .bin .sbb .q (.reg d false) src =>
    decide (d ≠ r) && !src.locked
  | .muldiv .mul .q src => decide (r ≠ .rax ∧ r ≠ .rdx) && !src.locked
  | .imulr .q d (.reg _ false) _ => decide (d ≠ r)
  | .ret => decide (r ≠ .rsp)
  | _ => Crypto.AES128CTR.X86_64.keepsRegister r i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
private theorem register_step (s : Cpu) (i : Instr) (r : GPR) (kept : keeps r i = true)
    (live : s.ms = none) : (step i s).regs.get r = s.regs.get r := by
  obtain ⟨op,n⟩ := i
  unfold keeps at kept
  split at kept
  · rename_i d src same
    simp only [Bool.and_eq_true] at kept
    obtain ⟨hd, unlock⟩ := kept
    change op = _ at same
    subst op
    have un : src.locked = false := by simpa using unlock
    rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live (by simp [Op.lockIllegal, Op.anyLocked, un])]
    exact Regs.get_set_ne _ _ _ _ (of_decide_eq_true hd)
  · rename_i d src same
    simp only [Bool.and_eq_true] at kept
    obtain ⟨hd, unlock⟩ := kept
    change op = _ at same
    subst op
    have different := of_decide_eq_true hd
    have un : src.locked = false := by simpa using unlock
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, un, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_ne, different]
  · rename_i d src same
    simp only [Bool.and_eq_true] at kept
    obtain ⟨hd, unlock⟩ := kept
    change op = _ at same
    subst op
    have un : src.locked = false := by simpa using unlock
    rw [Crypto.Poly1305.X86_64.step_adc_operand _ _ _ _ live (by simp [Op.lockIllegal, Op.anyLocked, un])]
    exact Regs.get_set_ne _ _ _ _ (of_decide_eq_true hd)
  · rename_i d src same
    simp only [Bool.and_eq_true] at kept
    obtain ⟨hd, unlock⟩ := kept
    change op = _ at same
    subst op
    rw [step_sbb_reg_op _ _ _ _ live (by simpa using unlock)]
    exact Regs.get_set_ne _ _ _ _ (of_decide_eq_true hd)
  · rename_i src same
    simp only [Bool.and_eq_true] at kept
    obtain ⟨outside, un⟩ := kept
    obtain ⟨rax,rdx⟩ := of_decide_eq_true outside
    change op = _ at same
    subst op
    change (step (Crypto.X86_64.mulOperand src n) s).regs.get r = _
    rw [Crypto.X86_64.step_multiply _ _ _ live (by simpa using un)]
    simp [Cpu.setMdPair, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get_set_ne,
      rax, rdx, Ne.symm rax, Ne.symm rdx]
  · rename_i d src imm same
    change op = _ at same
    subst op
    have h := of_decide_eq_true kept
    cases imm <;>
      simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
        Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, imulrEncodable, Regs.get_set_ne, h]
  · rename_i same
    change op = _ at same
    subst op
    have h : r ≠ .rsp := of_decide_eq_true kept
    simp [step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Cpu.popValue, Cpu.setRipChecked,
      Cpu.setRip, Cpu.setReg, Cpu.halt, Regs.get_set_ne, h, Ne.symm h]
    split <;> simp [h, Ne.symm h, Regs.get_set_ne]
  · exact Crypto.AES128CTR.X86_64.keeps_register s r _ kept

theorem platform_step (s : Cpu) (i : Instr) (form : LocalForm i) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | scalar known => exact scalar_platform_frame i s known
  | conditional d r n h | multiply r n h =>
    subst i
    simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setMdPair, Flags.mulFlags, platformState]
  | multiplyMemory ea len unlocked same =>
    subst i
    change platformState (step (Crypto.X86_64.mulOperand (.mem ea) len) s) = platformState s
    rw [Crypto.X86_64.step_multiply_memory s ea len live unlocked]
    rfl
  | multiplyLow d r imm n h =>
    subst i
    cases imm <;>
      simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
        Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, imulrEncodable, Flags.mulFlags, platformState]

theorem replay_frame {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event} (path : Replay instructions base a s ops events t)
    (kept : ∀ i ∈ ops, ∀ r : Fin 6, keeps (savedReg r) i = true) :
    (∀ r : Fin 6, t.regs.get (savedReg r) = s.regs.get (savedReg r)) ∧ platformState t = platformState s := by
  induction path with
  | nil => exact ⟨fun _ => rfl,rfl⟩
  | step live _ form _ _ _ ih =>
    obtain ⟨regs, platform⟩ := ih (fun i hit => kept i (List.mem_cons_of_mem _ hit))
    exact ⟨fun r => (regs r).trans (register_step _ _ _ (kept _ List.mem_cons_self r) live),
      platform.trans (platform_step _ _ form live)⟩

set_option maxRecDepth 32768 in
theorem program_frame {base : Val} {a : Authority} {s t : Cpu}
    {events : List Crypto.X86_64.Event} (path : Replay instructions base a s program events t) :
    (∀ r : Fin 6, t.regs.get (savedReg r) = s.regs.get (savedReg r)) ∧ platformState t = platformState s := by
  apply replay_frame path
  intro i hit r
  have all : ∀ r : Fin 6, program.all (keeps (savedReg r)) = true := by decide +kernel
  exact List.all_eq_true.mp (all r) i hit

end Crypto.X25519.Mul.Standard.X86_64
