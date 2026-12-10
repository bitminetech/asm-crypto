import Proofs.BlsG1Neg.RISCV64ActualFrame
import Proofs.BlsG1Neg.RISCV64CopyTrace

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.BlsG1Neg.RISCV64 (saved observations observations_append)

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)

def frameEvents (write : Bool) (pc sp : Addr) : List (Reg × Nat) → List (List Access)
  | [] => []
  | (_, i) :: tail =>
    let adr := sp + BitVec.ofNat 64 (48 + 8 * i)
    [.fetch pc 2, if write then .write adr .double else .read adr .double] ::
      frameEvents write (pc + 2#64) sp tail

theorem save_store_trace (slots : List (Reg × Nat)) (s : CPU) :
    observations (saveStores slots) s = frameEvents true s.pc (s.reg 2#5) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨r, i⟩ := slot
    let next := (s.advance 2).write
      (s.mem.write64 (s.reg 2#5 + BitVec.ofNat 64 (48 + 8 * i)) (s.reg r))
    change [.fetch s.pc 2, .write (s.reg 2#5 + BitVec.ofNat 64 (48 + 8 * i)) .double] ::
      observations (saveStores tail) next = _
    rw [ih]
    rfl

theorem restore_load_trace (slots : List (Reg × Nat)) (s : CPU) (kept : ∀ item ∈ slots, item.1 ≠ 2#5) :
    observations (restoreLoads slots) s = frameEvents false s.pc (s.reg 2#5) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨r, i⟩ := slot
    let next := (s.advance 2).put r
      (s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (48 + 8 * i)))
    have sp : next.reg 2#5 = s.reg 2#5 := by
      simp only [next, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
      exact if_neg (Ne.symm (kept (r, i) List.mem_cons_self))
    change [.fetch s.pc 2, .read (s.reg 2#5 + BitVec.ofNat 64 (48 + 8 * i)) .double] ::
      observations (restoreLoads tail) next = _
    rw [ih next (fun item hi => kept item (List.mem_cons_of_mem _ hi)), sp]
    rfl

theorem prologue_events (s : CPU) :
    observations prologue s = [.fetch s.pc 2] ::
      frameEvents true (s.pc + 2#64) (frameBase s) frameSaved.zipIdx := by
  rw [prologue_split]
  change [.fetch s.pc 2] :: observations (saveStores frameSaved.zipIdx) ((scalar (.addi 2 2 (-112#64)) 2).step s) = _
  rw [reserve_effect, save_store_trace, reserve_stack]
  rfl

private theorem load_pc (slots : List (Reg × Nat)) (s : CPU) :
    (execute (restoreLoads slots) s).pc = s.pc + BitVec.ofNat 64 (2 * slots.length) := by
  induction slots generalizing s with
  | nil => exact (BitVec.add_zero _).symm
  | cons slot tail ih =>
    obtain ⟨r, i⟩ := slot
    let next := (s.advance 2).put r (s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (48 + 8 * i)))
    change (execute (restoreLoads tail) next).pc = _
    rw [ih]
    change s.pc + 2#64 + BitVec.ofNat 64 (2 * tail.length) = _
    simp only [List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm (2#64) (BitVec.ofNat 64 (2 * tail.length))]

theorem epilogue_events (s : CPU) :
    observations afterCall s = [.fetch s.pc 2] ::
      frameEvents false (s.pc + 2#64) (s.reg 2#5) frameSaved.zipIdx ++
        [[.fetch (s.pc + 8#64) 2], [.fetch (s.pc + 10#64) 2]] := by
  change [.fetch s.pc 2] ::
    observations (restoreLoads frameSaved.zipIdx ++ [scalar (.addi 2 2 112) 2, scalar .ret 2])
      ((scalar (.addi 10 0 0) 2).step s) = _
  rw [status_instruction, observations_append, restore_load_trace _ _ (by decide +kernel)]
  let t := execute (restoreLoads frameSaved.zipIdx) (clearStatus s)
  have pc : t.pc = s.pc + 8#64 := by
    rw [show t.pc = _ from load_pc frameSaved.zipIdx (clearStatus s)]
    change s.pc + 2#64 + 6#64 = _
    rw [BitVec.add_assoc]
    rfl
  have sp : (clearStatus s).reg 2#5 = s.reg 2#5 := by
    change (s.put 10#5 0#64).reg 2#5 = _
    simp (config := {decide := true})
  rw [sp]
  change _ :: (_ ++ [[Access.fetch t.pc 2], [Access.fetch (t.pc + 2#64) 2]]) = _
  rw [pc, BitVec.add_assoc]
  rfl

end Crypto.BlsG1Neg.RISCV64Actual
