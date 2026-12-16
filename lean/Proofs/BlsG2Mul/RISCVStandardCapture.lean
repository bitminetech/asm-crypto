import Proofs.BlsG2Mul.RISCVStandardEntry
import Proofs.BlsG1Double.RISCVStandardCapture

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution savedOffset)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot FrameSlot)

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

private theorem execute_cons (head : Op) (tail : List Op) (s : CPU) :
    execute (head :: tail) s = execute tail (head.step s) := rfl

private theorem poly_execute_cons (head : Crypto.Poly1305.RISCV64.Op) (tail : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    Crypto.Poly1305.RISCV64.execute (head :: tail) s = Crypto.Poly1305.RISCV64.execute tail (head.step s) := rfl

private def prologue : List Op :=
  scalar (.addi 2 2 (-688#64)) 4 ::
    frameSlots.map (fun slot => scalar (.store .double slot.register 2 (savedOffset 576 slot))
      (if (savedOffset 576 slot).toNat < 512 then 2 else 4))

theorem prologue_image : span 0 14 = prologue := by decide +kernel

private def saveStep (wide : Bool) (s : CPU) (slot : FrameSlot) :=
  (s.advance (if wide && 512 ≤ (savedOffset 576 slot).toNat then 4 else 2)).write
    (s.mem.write64 (s.reg 2 + savedOffset 576 slot) (s.reg slot.register))

private theorem spill_step (wide : Bool) (slots : List FrameSlot) (s : CPU) :
    execute (slots.map (fun slot => scalar (.store .double slot.register 2 (savedOffset 576 slot))
      (if wide && 512 ≤ (savedOffset 576 slot).toNat then 4 else 2))) s =
    slots.foldl (saveStep wide) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change execute _ (saveStep wide s slot) = _
    exact ih _

private theorem poly_spill_step (slots : List FrameSlot) (s : CPU) :
    Crypto.Poly1305.RISCV64.execute
      (slots.map (fun slot => Crypto.Poly1305.RISCV64.scalar
        (.store .double slot.register 2 (savedOffset 576 slot)) 2)) s =
    slots.foldl (saveStep false) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change Crypto.Poly1305.RISCV64.execute _ (saveStep false s slot) = _
    exact ih _

private theorem spill_same (slots : List FrameSlot) (s t : CPU)
    (regs : s.regs = t.regs) (mem : s.mem = t.mem) :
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
      rw [mem, values, values]

attribute [local irreducible] Crypto.BlsG2MulProfileImage.riscvInstructions

theorem prologue_effect (s : CPU) :
    let t := execute prologue s
    t.regs = (s.put 2 (s.reg 2 - 688#64)).regs ∧
    t.mem = writeWords s.mem (s.reg 2-112#64) (fun i => s.reg (frameSlot i).register) 13 ∧
    t.pc = s.pc+56#64 := by
  let a := (s.advance 4).put 2 (s.reg 2 + (-688#64))
  let b := (s.advance 2).put 2 (s.reg 2 + (-688#64))
  have code : execute prologue s = frameSlots.foldl (saveStep true) a := by
    unfold prologue
    rw [execute_cons]
    have first : (scalar (.addi 2 2 (-688#64)) 4).step s = a := rfl
    rw [first]
    have step : (fun slot : FrameSlot => scalar (.store .double slot.register 2 (savedOffset 576 slot))
        (if (savedOffset 576 slot).toNat < 512 then 2 else 4)) =
        (fun slot : FrameSlot => scalar (.store .double slot.register 2 (savedOffset 576 slot))
        (if true && 512 ≤ (savedOffset 576 slot).toNat then 4 else 2)) := by
      funext slot
      by_cases short : (savedOffset 576 slot).toNat < 512 <;> simp [short, Nat.not_le.mpr, Nat.le_of_not_gt]
    rw [step]
    exact spill_step true _ _
  have old : Crypto.Poly1305.RISCV64.execute (callerEnter 576) s =
      frameSlots.foldl (saveStep false) b := by
    unfold callerEnter
    rw [poly_execute_cons]
    have first : (Crypto.Poly1305.RISCV64.scalar
        (.addi 2#5 2#5 (-BitVec.ofNat 64 (576+112))) 2).step s = b := rfl
    rw [first]
    exact poly_spill_step frameSlots b
  have same := spill_same frameSlots a b rfl rfl
  have ⟨regs, pc, mem⟩ := caller_enter_execution s 576
  change (execute prologue s).regs = _ ∧ (execute prologue s).mem = _ ∧ (execute prologue s).pc = _
  refine ⟨?_, ?_, ?_⟩
  · rw [code, same.1, ← old]
    exact regs
  · rw [code, same.2, ← old]
    exact mem
  · rw [code]
    have pc_fold (slots : List FrameSlot) (q : CPU) :
        (slots.foldl (saveStep true) q).pc =
          q.pc + BitVec.ofNat 64 ((slots.map fun slot =>
            if 512 ≤ (savedOffset 576 slot).toNat then 4 else 2).sum) := by
      induction slots generalizing q with
      | nil => simp
      | cons slot tail ih =>
        simp only [List.foldl_cons, ih, saveStep, CPU.write, Bool.true_and,
          Crypto.RISCV64.pc_advance, List.map_cons, List.sum_cons, decide_eq_true_eq,
          BitVec.ofNat_add, BitVec.add_assoc]
    rw [pc_fold]
    change s.pc + 4#64 + BitVec.ofNat 64 _ = _
    rw [BitVec.add_assoc]
    rfl

#print axioms prologue_effect
end Crypto.BlsG2Mul.Standard.RISCV64
