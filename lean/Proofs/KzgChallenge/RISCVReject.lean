import Proofs.KzgChallenge.RISCVCapacity
import Proofs.KzgChallenge.RISCVFetched

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace Crypto.Kzg.Challenge.RISCV64.Qualified

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_outside enteredFrame_reg
  enteredFrame_pc restoredFrame epilogue_restores restoredFrame_memory returned_other_register frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem capacity_ops (image : Image) :
    fragmentOps image .capacity = guardCode ∧
    fragmentOps image .short = [scalar (.addi 10 0 1) 2] ∧
    fragmentOps image .success = [scalar (.jump 4) 2] := by
  cases image <;> decide +kernel

theorem save_execution (image : Image) (s : CPU) :
    execute (fragmentOps image .save) s = enteredFrame .key s := by
  have run := frame_run image s
  rw [frame_decode, Option.map_some] at run
  have saved : fragmentOps image .save =
      (Crypto.HMACSHA256.RISCV64.enterCode .key).map (fun i => Op.core (.core i)) := by
    cases image <;> decide +kernel
  rw [saved]
  exact Option.some.inj run

theorem restore_execution (image : Image) (s : CPU) :
    execute (fragmentOps image .exit) s = restoredFrame .key s := by
  have run := exit_run image s
  rw [exit_decode, Option.map_some] at run
  simp only [fragmentOps, exit_decode, Option.getD_some]
  exact Option.some.inj run

def capacityOutside (s : CPU) : Prop :=
  ∀ i : Fin 8, 104 ≤ (s.reg 12#5 + BitVec.ofNat 64 i.val - (s.reg 2#5 - 112#64)).toNat

theorem saved_capacity (s : CPU) (outside : capacityOutside s) :
    (enteredFrame .key s).mem.read64 ((enteredFrame .key s).reg 12#5) =
      s.mem.read64 (s.reg 12#5) := by
  rw [enteredFrame_reg _ _ _ (by decide)]
  apply read64_eq_of_cells
  intro i
  apply enteredFrame_outside
  simpa [Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
    Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset] using outside i

def passed (s : CPU) : CPU :=
  ((s.advance 16).put 5#5 (s.mem.read64 (s.reg 12#5))).put 6#5 131240#64

theorem pass_effect (s : CPU) (enough : 131240 ≤ (s.mem.read64 (s.reg 12#5)).toNat) :
    execute guardCode s = passed s := by
  simp (config := {decide := true}) [execute, guardCode, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load]
  simp (config := {decide := true}) [CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc,
    Crypto.RISCV64.Branch.taken, BitVec.ult, Vector.set_set, passed]
  exact enough

def guarded (image : Image) (s : CPU) : CPU :=
  execute (fragmentOps image .capacity) (execute (fragmentOps image .save) s)

theorem enough_effect (image : Image) (s : CPU) (outside : capacityOutside s)
    (enough : 131240 ≤ (s.mem.read64 (s.reg 12#5)).toNat) :
    guarded image s = passed (enteredFrame .key s) := by
  rw [guarded, save_execution, (capacity_ops image).1, pass_effect]
  rwa [saved_capacity _ outside]

def rejected (image : Image) (s : CPU) : CPU :=
  execute (fragmentOps image .exit) (execute (fragmentOps image .short) (guarded image s))

theorem reject_effect (image : Image) (s : CPU) (outside : capacityOutside s)
    (aligned : (s.reg 1#5).toNat % 2 = 0)
    (short : (s.mem.read64 (s.reg 12#5)).toNat < 131240) :
    let g := guarded image s
    let body := execute (fragmentOps image .short) g
    let out := rejected image s
    g.pc = s.pc + 206#64 ∧ body.pc = s.pc + 208#64 ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = 1#64 ∧
    (∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) ∧
    (∀ p, 104 ≤ (p - (s.reg 2#5 - 112#64)).toNat → out.mem.cells p = s.mem.cells p) := by
  let g := guarded image s
  let body := execute (fragmentOps image .short) g
  have ge : g.mem = (enteredFrame .key s).mem ∧ g.reg 2#5 = (enteredFrame .key s).reg 2#5 ∧
      g.pc = s.pc + 206#64 := by
    have h := guard_effect (enteredFrame .key s)
    rw [saved_capacity _ outside, if_pos short, enteredFrame_pc, BitVec.add_assoc] at h
    unfold g guarded
    rw [save_execution, (capacity_ops image).1]
    exact h
  have be : body.mem = g.mem ∧ body.reg 2#5 = g.reg 2#5 ∧ body.pc = g.pc + 2#64 ∧
      body.reg 10#5 = 1#64 := by
    unfold body
    rw [(capacity_ops image).2.1]
    simp (config := {decide := true}) [execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
    exact Crypto.RISCV64.reg_zero g
  have mem := be.1.trans ge.1
  have restore := epilogue_restores .key s body (be.2.1.trans ge.2.1) aligned
    (fun i => by dsimp; rw [mem])
  dsimp only
  rw [rejected, restore_execution]
  refine ⟨ge.2.2, be.2.2.1.trans ?_, restore.2.1, restore.1, ?_, restore.2.2, ?_⟩
  · rw [ge.2.2, BitVec.add_assoc]; rfl
  · exact (returned_other_register .key body 10#5 (by decide) (by decide +kernel)).trans be.2.2.2
  · intro p hp
    change (restoredFrame .key body).mem.cells p = _
    rw [restoredFrame_memory, mem]
    exact enteredFrame_outside .key s p (by simpa [Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
      Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset] using hp)

#print axioms enough_effect
#print axioms reject_effect

end Crypto.Kzg.Challenge.RISCV64.Qualified
