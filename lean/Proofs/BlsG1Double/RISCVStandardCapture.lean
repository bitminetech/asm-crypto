import Proofs.BlsG1Double.RISCVStandardResources

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG1Double.Standard.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero reg_put reg_advance pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (execute execute_append callerEnter caller_enter_execution savedOffset)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot FrameSlot)

private theorem execute_cons (head : Crypto.Poly1305.RISCV64.Op) (tail : List Crypto.Poly1305.RISCV64.Op)
    (s : CPU) : execute (head::tail) s = execute tail (head.step s) := rfl

private def saveStep (wide : Bool) (s : CPU) (slot : FrameSlot) :=
  (s.advance (if wide && 512 ≤ (savedOffset 480 slot).toNat then 4 else 2)).write
    (s.mem.write64 (s.reg 2 + savedOffset 480 slot) (s.reg slot.register))

private theorem spill_step (wide : Bool) (slots : List FrameSlot) (s : CPU) :
    execute (slots.map (fun slot => scalar (.store .double slot.register 2 (savedOffset 480 slot))
      (if wide && 512 ≤ (savedOffset 480 slot).toNat then 4 else 2))) s =
    slots.foldl (saveStep wide) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons s tail ih =>
    change execute _ (saveStep wide _ _) = _
    exact ih _

private theorem spill_same (slots : List FrameSlot) (s t : CPU) (regs : s.regs = t.regs) (mem : s.mem = t.mem) :
    let first := slots.foldl (saveStep true) s
    let next := slots.foldl (saveStep false) t
    first.regs = next.regs ∧ first.mem = next.mem := by
  induction slots generalizing s t with
  | nil => exact ⟨regs,mem⟩
  | cons slot rest ih =>
    apply ih
    · exact regs
    · have values (r : Reg) : s.reg r = t.reg r := by unfold CPU.reg; rw [regs]
      change s.mem.write64 (s.reg 2 + _) (s.reg slot.register) =
        t.mem.write64 (t.reg 2 + _) (t.reg slot.register)
      rw [mem,values,values]

theorem enter_effect (s : CPU) :
    let t := execute enter s
    t.regs = (s.put 2 (layout s).work).regs ∧
    t.mem = writeWords s.mem (s.reg 2-112#64) (fun i => s.reg (frameSlot i).register) 13 ∧
    t.pc = s.pc+48#64 := by
  let a := (s.advance 4).put 2 (s.reg 2 + (-592#64))
  let b := (s.advance 2).put 2 (s.reg 2 + (-592#64))
  have code : execute enter s = frameSlots.foldl (saveStep true) a := by
    unfold enter
    rw [execute_cons]
    have first : (scalar (.addi 2 2 (-592#64)) 4).step s = a := rfl
    rw [first]
    have step : (fun slot : FrameSlot => scalar (.store .double slot.register 2 (savedOffset 480 slot))
        (if (savedOffset 480 slot).toNat < 512 then 2 else 4)) =
        (fun slot : FrameSlot => scalar (.store .double slot.register 2 (savedOffset 480 slot))
        (if true && 512 ≤ (savedOffset 480 slot).toNat then 4 else 2)) := by
      funext slot
      by_cases short : (savedOffset 480 slot).toNat < 512 <;> simp [short, Nat.not_le.mpr, Nat.le_of_not_gt]
    rw [step]
    exact spill_step true _ _
  have old : execute (callerEnter 480) s = frameSlots.foldl (saveStep false) b := by
    unfold callerEnter
    rw [execute_cons]
    have first : (Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 (-BitVec.ofNat 64 (480+112))) 2).step s = b := rfl
    rw [first]
    simpa only [Bool.false_and, if_false] using spill_step false frameSlots b
  have same := spill_same frameSlots a b rfl rfl
  have ⟨regs, pc, mem⟩ := caller_enter_execution s 480
  change (execute enter s).regs = _ ∧ (execute enter s).mem = _ ∧ (execute enter s).pc = _
  refine ⟨?_,?_,?_⟩
  · rw [code, same.1, ← old]
    exact regs
  · rw [code, same.2, ← old]
    exact mem
  · rw [code]
    have pc_fold (slots : List FrameSlot) (q : CPU) :
        (slots.foldl (saveStep true) q).pc =
          q.pc + BitVec.ofNat 64 ((slots.map fun slot =>
            if 512 ≤ (savedOffset 480 slot).toNat then 4 else 2).sum) := by
      induction slots generalizing q with
      | nil => simp
      | cons slot tail ih =>
        simp only [List.foldl_cons, ih, saveStep, CPU.write, Bool.true_and, pc_advance, List.map_cons,
          List.sum_cons, decide_eq_true_eq, BitVec.ofNat_add, BitVec.add_assoc]
    rw [pc_fold]
    change s.pc + 4#64 + BitVec.ofNat 64 _ = _
    rw [BitVec.add_assoc]
    rfl

structure Captured (s t : CPU) : Prop where
  src : t.reg 18 = (layout s).source
  dst : t.reg 9 = (layout s).destination
  stack : t.reg 2 = (layout s).work
  memory : t.mem = writeWords s.mem (s.reg 2-112#64) (fun i => s.reg (frameSlot i).register) 13
  pc : t.pc = s.pc+52#64

theorem capture_effect (s : CPU) : Captured s (execute capture s) := by
  obtain ⟨regs,mem,pc⟩ := enter_effect s
  have known (reg : Reg) : (execute enter s).reg reg = (s.put 2 (layout s).work).reg reg := by
    unfold CPU.reg
    rw [regs]
  rw [capture, execute_append]
  generalize save : execute enter s = t
  rw [save] at mem pc known
  constructor <;>
    simp [layout, execute, scalar, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_zero, reg_put, reg_advance, pc_put, pc_advance, mem, pc, known, BitVec.add_assoc]

end Crypto.BlsG1Double.Standard.RISCV64
