import Proofs.BlsG2Affine.X86Dispatch
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.BlsFp2Neg.X86Entry
import X86.Theorems

namespace Crypto.BlsG2Affine.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.P256.ModAdd.X86_64 (checkFragment)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def copyBody := copyLoop.take 4
def copyDecrement : Instr := ⟨.un .dec .d (.reg .r8), 3⟩
def copyBranch : Instr := ⟨.jcc .ne (-19#64), 2⟩

def copyStart (i : Fin 2) : Nat := if i = 0 then 93 else 146

def copyHead (i : Fin 2) : Nat :=
  copyStart i + ((copySetup i).map Instr.len).sum

theorem copy_offset (i : Fin 2) : copyHead i + 19 = if i = 0 then 125 else 179 := by
  fin_cases i <;> decide +kernel

theorem copy_setup_checked (i : Fin 2) :
    checkFragment x86Instructions (copyStart i) (copySetup i) = true := by
  fin_cases i <;> decide +kernel

theorem copy_body_checked (i : Fin 2) :
    checkFragment x86Instructions (copyHead i) copyBody = true := by
  fin_cases i <;> decide +kernel

theorem copy_latch_checked (i : Fin 2) :
    Crypto.X86_64.FieldReplay.decodeAt decoder x86Instructions (copyHead i + 14) = some copyDecrement ∧
    Crypto.X86_64.FieldReplay.decodeAt decoder x86Instructions (copyHead i + 17) = some copyBranch := by
  fin_cases i <;> decide +kernel

private theorem add_imm (s : Cpu) (reg : GPR) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg reg) (.imm 8), 4⟩ s =
      ((s.setFlags (Flags.add .q (s.regs.get reg) 8#64 s.flags)).setReg .q reg
        (s.regs.get reg + 8#64)).setRip (s.rip + 4#64) := by
  simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Value.trunc_q, Value.writeView_q, Flags.addResult, wellFormed2]

structure BodyEffect (s out : Cpu) : Prop where
  memory : out.mem = s.mem.writeSize .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rcx))
  src : out.regs.get .rcx = s.regs.get .rcx + 8#64
  dst : out.regs.get .rdx = s.regs.get .rdx + 8#64
  pc : out.rip = s.rip + 14#64
  live : out.ms = none
  kept : ∀ r ∉ [GPR.rax, .rcx, .rdx], out.regs.get r = s.regs.get r

theorem copy_body_effect (s : Cpu) (live : s.ms = none) :
    BodyEffect s (execute copyBody s) := by
  unfold copyBody
  simp only [copyLoop, List.take_succ_cons, List.take_zero, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl, step_mov_mem_reg .q _ .rax (by exact live) rfl,
    add_imm _ .rcx (by exact live), add_imm _ .rdx (by exact live)]
  constructor
  all_goals simp (config := {decide := true}) [Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, fromReg,
    Value.writeView_q, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get_set_ne, live, BitVec.add_assoc]
  intro r hA hC hD
  exact by simp [Regs.get_set_ne, Ne.symm hA, Ne.symm hC, Ne.symm hD]

def copyNextCount (s : Cpu) : Val := Flags.subResult .d (Value.trunc .d (s.regs.get .r8)) 1

theorem copy_latch (s : Cpu) (live : s.ms = none) (canonicalTarget : canonical (s.rip - 14#64) = true) :
    let out := execute [copyDecrement, copyBranch] s
    out.rip = (if Value.isZero .d (copyNextCount s) then s.rip + 5#64 else s.rip - 14#64) ∧
      out.regs.get .r8 = Value.trunc .d (copyNextCount s) ∧ out.mem = s.mem ∧ out.ms = none ∧
      ∀ r ≠ .r8, out.regs.get r = s.regs.get r := by
  let lowered := step copyDecrement s
  have dec : lowered =
      ((s.setFlags (Flags.dec .d (Value.trunc .d (s.regs.get .r8)) s.flags)).setReg .d .r8
        (copyNextCount s)).setRip (s.rip + 3#64) := step_dec_reg .d .r8 live
  have atBranch : lowered.rip = s.rip + 3#64 := (congrArg Cpu.rip dec).trans rfl
  have running : lowered.ms = none := (congrArg Cpu.ms dec).trans live
  have zero : lowered.flags.zf = Value.isZero .d (copyNextCount s) :=
    (congrArg (fun cpu : Cpu => cpu.flags.zf) dec).trans rfl
  have target : lowered.rip + 2#64 + (-19#64) = s.rip - 14#64 := by
    rw [atBranch, BitVec.sub_eq_add_neg]
    simp only [BitVec.add_assoc]
    rfl
  have fall : lowered.rip + 2#64 = s.rip + 5#64 := by rw [atBranch, BitVec.add_assoc]; rfl
  have branch := step_jcc (len := 2) .ne (-19#64) running (fun _ => by
    change canonical (lowered.rip + 2#64 + (-19#64)) = true
    rwa [target])
  have shape : execute [copyDecrement, copyBranch] s = step copyBranch lowered := rfl
  dsimp only
  rw [shape, show step copyBranch lowered = _ from branch]
  have lowers : lowered.regs.get .r8 = Value.trunc .d (copyNextCount s) := by
    rw [dec]
    simp only [Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Regs.get_set_same, Bool.false_eq_true, if_false]
  have kept (r : GPR) (different : r ≠ .r8) : lowered.regs.get r = s.regs.get r := by
    rw [dec]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm different)
  refine ⟨?_, lowers, (congrArg Cpu.mem dec).trans rfl, running, kept⟩
  change (if Cc.ne.eval lowered.flags then lowered.rip + 2#64 + (-19#64) else lowered.rip + 2#64) = _
  rw [target, fall]
  simp only [Cc.eval, zero]
  cases Value.isZero .d (copyNextCount s) <;> rfl

structure SetupEffect (i : Fin 2) (s out : Cpu) : Prop where
  memory : out.mem = s.mem
  src : out.regs.get .rcx = s.regs.get .rsp
  dst : out.regs.get .rdx = s.regs.get .rbx + BitVec.ofNat 64 (96 * i.val)
  counter : out.regs.get .r8 = 12#64
  pc : out.rip = s.rip + BitVec.ofNat 64 (((copySetup i).map Instr.len).sum)
  live : out.ms = none
  kept : ∀ r, r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → out.regs.get r = s.regs.get r

theorem copy_setup_effect (i : Fin 2) (s : Cpu) (live : s.ms = none) :
    SetupEffect i s (execute (copySetup i) s) := by
  let d := Crypto.BlsFp6Mul.X86_64.address .rdx .rbx (96 * i.val)
  let u := Crypto.BlsFp6Mul.X86_64.address .rcx .rsp 0
  have first := lea_reg s .rcx .rsp 0#64 u.len live
  change step u s = _ at first
  have after := congrArg Cpu.ms first
  have second := lea_reg (step u s) .rdx .rbx (BitVec.ofNat 64 (96 * i.val)) d.len (after.trans live)
  change step d (step u s) = _ at second
  have running : (step d (step u s)).ms = none := (congrArg Cpu.ms second).trans (after.trans live)
  unfold copySetup
  change SetupEffect i s (step ⟨.mov .d (.reg .r8) (.imm 12), 6⟩ (step d (step u s)))
  rw [step_mov_reg_imm .d .r8 12 running, second, first]
  constructor
  all_goals simp (config := {decide := true}) [copySetup, u, d, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q,
    Regs.get_set_ne, live, Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]
  · rfl
  · intro r hC hD hN
    simp [Regs.get_set_ne, Ne.symm hC, Ne.symm hD, Ne.symm hN]

theorem loop_split : copyLoop = copyBody ++ [copyDecrement, copyBranch] := rfl

theorem loop_count (j : Fin 12) :
    Value.trunc .d (Flags.subResult .d (Value.trunc .d (BitVec.ofNat 64 (12 - j.val))) 1) =
      BitVec.ofNat 64 (12 - (j.val + 1)) ∧
    Value.isZero .d (Flags.subResult .d (Value.trunc .d (BitVec.ofNat 64 (12 - j.val))) 1) =
      decide (j.val + 1 = 12) := by
  fin_cases j <;> decide +kernel

end Crypto.BlsG2Affine.X86_64

