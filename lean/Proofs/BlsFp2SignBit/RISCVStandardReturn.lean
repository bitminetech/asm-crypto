import Proofs.BlsFp2SignBit.RISCVStandardEntry
import Proofs.BlsFpCanonical.RISCVReturn
import Proofs.BlsFpSignBit.RISCVStandardFinish

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.BlsFpCanonical.RISCV64 (saved savedReg)

def restoreLoads (slots : List (Reg × Nat)) : List Op :=
  slots.map (fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (16 + 8 * i))) 2)

private def restoreSlot (stack : Addr) (memory : Arm64.Memory) (s : CPU) (slot : Reg × Nat) : CPU :=
  s.put slot.1 (memory.read64 (stack + BitVec.ofNat 64 (16 + 8 * slot.2)))

def restoredWords (s : CPU) := saved.zipIdx.foldl (restoreSlot (s.reg 2#5) s.mem) s

private theorem keep_advance (stack : Addr) (memory : Arm64.Memory) (slots : List (Reg × Nat))
    (s : CPU) (bytes : Nat) :
    slots.foldl (restoreSlot stack memory) (s.advance bytes) =
      (slots.foldl (restoreSlot stack memory) s).advance bytes := by
  induction slots generalizing s with
  | nil => rfl
  | cons item remain ih =>
    change remain.foldl (restoreSlot stack memory) ((restoreSlot stack memory s item).advance bytes) = _
    exact ih _

private theorem load_slots (s : CPU) (slots : List (Reg × Nat)) (notSP : ∀ item ∈ slots, item.1 ≠ 2#5) :
    execute (restoreLoads slots) s =
      {(slots.foldl (restoreSlot (s.reg 2#5) s.mem) s) with pc := s.pc + BitVec.ofNat 64 (2 * slots.length)} := by
  induction slots generalizing s with
  | nil => simp [restoreLoads, execute]
  | cons slot rest ih =>
    let next := restoreSlot (s.reg 2#5) s.mem s slot
    let advanced := next.advance 2
    change execute (restoreLoads rest) advanced = _
    rw [ih _ (fun item inTail => notSP item (List.mem_cons_of_mem _ inTail))]
    have sameStack : advanced.reg 2#5 = s.reg 2#5 := by
      simp only [advanced, next, restoreSlot, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put]
      exact if_neg (Ne.symm (notSP slot List.mem_cons_self))
    have sameMemory : advanced.mem = s.mem := rfl
    rw [sameStack, sameMemory]
    change {(rest.foldl (restoreSlot (s.reg 2#5) s.mem) (next.advance 2)) with
      pc := advanced.pc + BitVec.ofNat 64 (2 * rest.length)} = _
    rw [keep_advance]
    change {(rest.foldl (restoreSlot (s.reg 2#5) s.mem) next) with
      pc := s.pc + 2#64 + BitVec.ofNat 64 (2 * rest.length)} = _
    simp only [List.foldl_cons, List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm (2#64) (BitVec.ofNat 64 (2 * rest.length))]

def returnedCore (s : CPU) : CPU :=
  { (restoredWords s).put 2#5 (s.reg 2#5 + 128#64) with
    pc := s.mem.read64 (s.reg 2#5 + 16#64) &&& (-2#64) }

set_option maxRecDepth 14000 in
theorem return_core (s : CPU) : execute (restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 128) 2, scalar .ret 2]) s = returnedCore s := by
  change execute (restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 128) 2, scalar .ret 2]) s = _
  rw [execute_append, load_slots s _ (by decide +kernel)]
  simp (config := {decide := true}) [execute, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, returnedCore, restoredWords,
    saved, restoreSlot, CPU.reg, CPU.put, CPU.advance]

def returned (s : CPU) : CPU := returnedCore (Crypto.BlsFpSignBit.RISCV64.StandardCall.mark s)

theorem return_effect (s : CPU) : execute restore s = returned s := by
  change execute ([scalar (.addi 10 0 0) 2] ++
    (restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 128) 2, scalar .ret 2])) s = _
  rw [execute_append, Crypto.BlsFpSignBit.RISCV64.StandardCall.mark_effect]
  exact return_core _

set_option maxHeartbeats 5000000 in
theorem return_core_memory (s : CPU) : (returnedCore s).mem = s.mem := by
  have preserve (slots : List (Reg × Nat)) (t : CPU) :
      (slots.foldl (restoreSlot (s.reg 2#5) s.mem) t).mem = t.mem := by
    induction slots generalizing t with
    | nil => rfl
    | cons slot rest ih => exact ih (restoreSlot (s.reg 2#5) s.mem t slot)
  exact preserve saved.zipIdx s

theorem return_memory (s : CPU) : (returned s).mem = s.mem := by
  exact (return_core_memory _).trans (Crypto.BlsFpSignBit.RISCV64.StandardCall.mark_memory s)

theorem return_stack (s : CPU) : (returned s).reg 2#5 = s.reg 2#5 + 128#64 := by
  change ((restoredWords (Crypto.BlsFpSignBit.RISCV64.StandardCall.mark s)).put 2#5 _).reg 2#5 = _
  simp (config := {decide := true}) [Crypto.BlsFpSignBit.RISCV64.StandardCall.mark_stack]

set_option maxRecDepth 12000 in
theorem return_status (s : CPU) : (returned s).reg 10#5 = 0#64 := by
  simp (config := {decide := true}) [returned, returnedCore,
    Crypto.BlsFpSignBit.RISCV64.StandardCall.mark, restoredWords,
    saved, restoreSlot, CPU.reg, CPU.put, CPU.advance]

set_option maxRecDepth 12000 in
theorem return_saved (s : CPU) (i : Fin 13) : (returned s).reg (savedReg i) =
    s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (16 + 8 * i.val)) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> simp (config := {decide := true}) [returned, returnedCore, Crypto.BlsFpSignBit.RISCV64.StandardCall.mark, restoredWords, savedReg,
    saved, restoreSlot, CPU.reg, CPU.put, CPU.advance]

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
