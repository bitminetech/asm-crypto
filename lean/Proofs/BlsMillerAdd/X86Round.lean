import Proofs.BlsMillerAdd.X86Code
import Proofs.BlsFp12Conjugate.CopyMemory
import X86.Theorems

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
namespace Crypto.BlsMillerAdd.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

def copyBody := copyCycle.take 4
def copyDecrement : Instr := ⟨.un .dec .d (.reg .rcx), 2⟩
def copyBranch : Instr := ⟨.jcc .ne (-18#64), 2⟩

theorem add_imm (s : Cpu) (reg : GPR) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg reg) (.imm 8), 4⟩ s =
      ((s.setFlags (Flags.add .q (s.regs.get reg) 8#64 s.flags)).setReg .q reg
        (s.regs.get reg + 8#64)).setRip (s.rip + 4#64) := by
  simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Value.trunc_q, Value.writeView_q, Flags.addResult, wellFormed2]

structure BodyEffect (s out : Cpu) : Prop where
  memory : out.mem = s.mem.writeSize .q (s.regs.get .rdi) (s.mem.readSize .q (s.regs.get .rsi))
  src : out.regs.get .rsi = s.regs.get .rsi + 8#64
  dst : out.regs.get .rdi = s.regs.get .rdi + 8#64
  pc : out.rip = s.rip + 14#64
  live : out.ms = none
  kept : ∀ r ∉ [GPR.rax, .rsi, .rdi], out.regs.get r = s.regs.get r

theorem copy_body_effect (s : Cpu) (live : s.ms = none) :
    BodyEffect s (execute copyBody s) := by
  unfold copyBody
  simp only [copyCycle, Crypto.Poly1305.X86_64.loadWord, Crypto.Poly1305.X86_64.saveWord, List.take_succ_cons, List.take_zero, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl, step_mov_mem_reg .q _ .rax (by exact live) rfl,
    add_imm _ .rsi (by exact live), add_imm _ .rdi (by exact live)]
  constructor
  all_goals simp (config := {decide := true}) [Cpu.getReg, Ea.addr, Ea.offset, fromReg,
    Value.writeView_q, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get_set_ne, live, BitVec.add_assoc]
  intro r hA hC hD
  exact by simp [Regs.get_set_ne, Ne.symm hA, Ne.symm hC, Ne.symm hD]

def copyNextCount (s : Cpu) : Val := Flags.subResult .d (Value.trunc .d (s.regs.get .rcx)) 1

theorem copy_latch (s : Cpu) (live : s.ms = none) (canonicalTarget : canonical (s.rip - 14#64) = true) :
    let out := execute [copyDecrement, copyBranch] s
    out.rip = (if Value.isZero .d (copyNextCount s) then s.rip + 4#64 else s.rip - 14#64) ∧
      out.regs.get .rcx = Value.trunc .d (copyNextCount s) ∧ out.mem = s.mem ∧ out.ms = none ∧
      ∀ r ≠ .rcx, out.regs.get r = s.regs.get r := by
  let lowered := step copyDecrement s
  have dec : lowered =
      ((s.setFlags (Flags.dec .d (Value.trunc .d (s.regs.get .rcx)) s.flags)).setReg .d .rcx
        (copyNextCount s)).setRip (s.rip + 2#64) := step_dec_reg .d .rcx live
  have atBranch : lowered.rip = s.rip + 2#64 := (congrArg Cpu.rip dec).trans rfl
  have running : lowered.ms = none := (congrArg Cpu.ms dec).trans live
  have zero : lowered.flags.zf = Value.isZero .d (copyNextCount s) :=
    (congrArg (fun cpu : Cpu => cpu.flags.zf) dec).trans rfl
  have target : lowered.rip + 2#64 + (-18#64) = s.rip - 14#64 := by
    rw [atBranch, BitVec.sub_eq_add_neg]
    simp only [BitVec.add_assoc]
    rfl
  have fall : lowered.rip + 2#64 = s.rip + 4#64 := by rw [atBranch, BitVec.add_assoc]; rfl
  have branch := step_jcc (len := 2) .ne (-18#64) running (fun _ => by
    change canonical (lowered.rip + 2#64 + (-18#64)) = true
    rwa [target])
  have shape : execute [copyDecrement, copyBranch] s = step copyBranch lowered := rfl
  dsimp only
  rw [shape, show step copyBranch lowered = _ from branch]
  have lowers : lowered.regs.get .rcx = Value.trunc .d (copyNextCount s) := by
    rw [dec]
    simp only [Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Regs.get_set_same, Bool.false_eq_true, if_false]
  have kept (r : GPR) (different : r ≠ .rcx) : lowered.regs.get r = s.regs.get r := by
    rw [dec]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm different)
  refine ⟨?_, lowers, (congrArg Cpu.mem dec).trans rfl, running, kept⟩
  change (if Cc.ne.eval lowered.flags then lowered.rip + 2#64 + (-18#64) else lowered.rip + 2#64) = _
  rw [target, fall]
  simp only [Cc.eval, zero]
  cases Value.isZero .d (copyNextCount s) <;> rfl

theorem loop_split : copyCycle = copyBody ++ [copyDecrement, copyBranch] := rfl


theorem loop_count (total : Nat) (size : total = 24 ∨ total = 36) (j : Fin total) :
    Value.trunc .d (Flags.subResult .d (Value.trunc .d (BitVec.ofNat 64 (total - j.val))) 1) =
      BitVec.ofNat 64 (total - (j.val + 1)) ∧
    Value.isZero .d (Flags.subResult .d (Value.trunc .d (BitVec.ofNat 64 (total - j.val))) 1) =
      decide (j.val + 1 = total) := by
  rcases size with rfl | rfl <;> fin_cases j <;> decide +kernel

#print axioms add_imm
#print axioms copy_body_effect
#print axioms copy_latch
#print axioms loop_split
#print axioms loop_count

end Crypto.BlsMillerAdd.X86_64
