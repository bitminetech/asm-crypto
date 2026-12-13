import Proofs.KzgShiftVals.RISCVCode
import Proofs.X25519Add.RISCV64Frames
import Proofs.HMACSHA256.ARM64Memory
import Proofs.ModularAdd.RISCVAccess

/-!
The frame shared with Fr-from-u64 uses the same thirteen stack slots and 176-byte
local allocation. Only the frame transitions are needed here.
-/
namespace Crypto.Kzg.ShiftVals.RISCV64.Frame

open Crypto.Kzg.FrFromU64.RISCV64 (saved)
open Crypto.Kzg.ShiftVals.RISCV64 (shiftPrologue shiftEpilogue)
open Crypto.Poly1305.RISCV64 (DataGrants)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.HMACSHA256.ARM64 (writeWords)

def frameBase (s : CPU) : Addr := s.reg 2#5 - 176#64

def saveStores (slots : List (Reg × Nat)) : List Op :=
  slots.map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (64 + 8 * i))) 2)

private def writeSlots (s : CPU) (slots : List (Reg × Nat)) : Arm64.Memory :=
  slots.foldl (fun memory (r, i) => memory.write64
    (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i)) (s.reg r)) s.mem

private theorem store_slots (s : CPU) (slots : List (Reg × Nat)) :
    execute (saveStores slots) s = {s with pc := s.pc + BitVec.ofNat 64 (2 * slots.length), mem := writeSlots s slots} := by
  induction slots generalizing s with
  | nil =>
    change s = {s with pc := s.pc + 0#64}
    rw [BitVec.add_zero]
  | cons slot remaining ih =>
    obtain ⟨reg, i⟩ := slot
    let memory := s.mem.write64 (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i)) (s.reg reg)
    let next := {s with pc := s.pc + 2#64, mem := memory}
    change execute (saveStores remaining) next = _
    rw [ih]
    have time : next.pc + BitVec.ofNat 64 (2 * remaining.length) =
        s.pc + BitVec.ofNat 64 (2 * ((reg, i) :: remaining).length) := by
      change s.pc + 2#64 + BitVec.ofNat 64 (2 * remaining.length) = _
      simp only [List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
      rw [BitVec.add_comm (2#64) (BitVec.ofNat 64 (2 * remaining.length))]
    rw [time]
    rfl

def reserve (s : CPU) : CPU := {(s.put 2#5 (frameBase s)) with pc := s.pc + 2#64}

theorem reserve_stack (s : CPU) : (reserve s).reg 2#5 = frameBase s := by
  simp (config := {decide := true}) [reserve, CPU.reg, CPU.put]

private theorem reserve_other (s : CPU) (r : Reg) (different : r ≠ 2#5) :
    (reserve s).reg r = s.reg r := by
  change (s.put 2#5 (frameBase s)).reg r = s.reg r
  rw [Crypto.RISCV64.reg_put, if_neg different]
  split
  · rename_i zero
    subst r
    exact (Crypto.RISCV64.reg_zero s).symm
  · rfl

def frameMemory (s : CPU) : Arm64.Memory := writeSlots (reserve s) saved.zipIdx

theorem reserve_effect (s : CPU) : (scalar (.addi 2 2 (-176#64)) 2).step s = reserve s := by
  simp [reserve, frameBase, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.put, CPU.advance,
    BitVec.sub_eq_add_neg]

theorem prologue_split : shiftPrologue = [scalar (.addi 2 2 (-176#64)) 2] ++ saveStores saved.zipIdx := by decide +kernel

set_option maxRecDepth 8192 in
theorem frame_enter (s : CPU) :
    execute shiftPrologue s = {(s.put 2#5 (frameBase s)) with pc := s.pc + 28#64, mem := frameMemory s} := by
  have step : execute [scalar (.addi 2 2 (-176#64)) 2] s = reserve s := reserve_effect s
  rw [prologue_split, execute_append, step, store_slots]
  simp only [reserve, show saved.zipIdx.length = 13 by decide +kernel, BitVec.add_assoc]
  rfl

def framed (s : CPU) : CPU :=
  {(s.put 2#5 (frameBase s)) with pc := s.pc + 28#64, mem := frameMemory s}

def inputWord (value : Addr) (i : Nat) : Addr := if i = 0 then value else 0

private abbrev lift := Crypto.AES128CTR.RISCV64.Op.core

theorem phase_grants {size : Nat} {rs ws : List Reg} {ops : List Op} {s : CPU}
    (windows : SizedWindows size rs ws s) (checked : sizedPhaseChecked size rs ws (ops.map lift) = true) :
    DataGrants ops s := by
  have bridge : ∀ (steps : List Op) (cpu : CPU),
      Crypto.AES128CTR.RISCV64.DataGrants (steps.map lift) cpu ↔ DataGrants steps cpu := by
    intro steps cpu
    induction steps generalizing cpu with
    | nil => rfl
    | cons first later ih =>
      simp only [List.map_cons, Crypto.AES128CTR.RISCV64.DataGrants, DataGrants, ih,
        Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step]
  exact (bridge ops s).mp (sized_phase_grants windows checked)

private theorem fold_words (m : Arm64.Memory) (base : Addr) (src : Nat → Addr) (n : Nat) :
    (List.range n).foldl (fun mem i => mem.write64 (base + BitVec.ofNat 64 (8 * i)) (src i)) m =
      writeWords m base src n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl

theorem frame_words (s : CPU) :
    frameMemory s = writeWords s.mem (frameBase s + 64#64) (fun i => (reserve s).reg (saved[i]?.getD 0)) 13 := by
  have indexes : saved.zipIdx = (List.range 13).map (fun i => (saved[i]?.getD 0#5, i)) := by decide +kernel
  simp only [frameMemory]
  change saved.zipIdx.foldl (fun mem (r, i) =>
    mem.write64 ((reserve s).reg 2#5 + BitVec.ofNat 64 (64 + 8 * i)) ((reserve s).reg r)) (reserve s).mem = _
  rw [indexes, List.foldl_map]
  have empty : (reserve s).mem = s.mem := rfl
  rw [empty, reserve_stack]
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact fold_words _ _ _ _

def restoreLoads (slots : List (Reg × Nat)) : List Op :=
  slots.map (fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (64 + 8 * i))) 2)

private def loadWord (s : CPU) (stack : Addr) (memory : Arm64.Memory) (slot : Reg × Nat) : CPU :=
  s.put slot.1 (memory.read64 (stack + BitVec.ofNat 64 (64 + 8 * slot.2)))

def restoredWords (s : CPU) : CPU := saved.zipIdx.foldl (fun state => loadWord state (s.reg 2#5) s.mem) s

private theorem reload_advance (slots : List (Reg × Nat)) (s : CPU)
    (stack : Addr) (memory : Arm64.Memory) (width : Nat) :
    slots.foldl (fun state => loadWord state stack memory) (s.advance width) =
      (slots.foldl (fun state => loadWord state stack memory) s).advance width := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    change rest.foldl (fun state => loadWord state stack memory) ((loadWord s stack memory slot).advance width) = _
    exact ih _

private theorem read_slots (s : CPU) (slots : List (Reg × Nat)) (notStack : ∀ item ∈ slots, item.1 ≠ 2#5) :
    execute (restoreLoads slots) s =
      {(slots.foldl (fun state => loadWord state (s.reg 2#5) s.mem) s) with
        pc := s.pc + BitVec.ofNat 64 (2 * slots.length)} := by
  induction slots generalizing s with
  | nil =>
    change s = {s with pc := s.pc + 0#64}
    rw [BitVec.add_zero]
  | cons slot rest ih =>
    let next := loadWord s (s.reg 2#5) s.mem slot
    let advanced := next.advance 2
    have sameStack : advanced.reg 2#5 = s.reg 2#5 := by
      simp only [advanced, next, loadWord, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put]
      exact if_neg (Ne.symm (notStack slot List.mem_cons_self))
    change execute (restoreLoads rest) advanced = _
    rw [ih _ (fun item inTail => notStack item (List.mem_cons_of_mem _ inTail)), sameStack]
    have sameMemory : advanced.mem = s.mem := rfl
    rw [sameMemory]
    change {(rest.foldl (fun state => loadWord state (s.reg 2#5) s.mem) (next.advance 2)) with
      pc := advanced.pc + BitVec.ofNat 64 (2 * rest.length)} = _
    rw [reload_advance]
    change {(rest.foldl (fun state => loadWord state (s.reg 2#5) s.mem) next) with
      pc := s.pc + 2#64 + BitVec.ofNat 64 (2 * rest.length)} = _
    simp only [List.foldl_cons, List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm (2#64) (BitVec.ofNat 64 (2 * rest.length))]


def afterFrame (s : CPU) : CPU :=
  {(restoredWords s).put 2#5 (s.reg 2#5 + 176#64) with pc := s.mem.read64 (s.reg 2#5 + 64#64) &&& (-2#64)}

-- The two final steps use the restored return link and the original frame base.
set_option maxRecDepth 8192 in
theorem frame_exit (s : CPU) : execute shiftEpilogue s = afterFrame s := by
  have split : shiftEpilogue = restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 176) 2, scalar .ret 2] := by decide +kernel
  rw [split]
  rw [execute_append, read_slots s _ (by decide +kernel)]
  simp (config := {decide := true}) [execute, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, restoredWords, afterFrame,
    saved, loadWord, CPU.reg, CPU.put, CPU.advance]

private theorem frame_projection (s : CPU) (sp pc : Addr) :
    ({s.put 2#5 sp with pc} : CPU).mem = s.mem := rfl

set_option maxRecDepth 8192 in
theorem after_frame_memory (s : CPU) : (afterFrame s).mem = s.mem := by
  have preserve (slots : List (Reg × Nat)) (t : CPU) :
      (slots.foldl (fun state => loadWord state (s.reg 2#5) s.mem) t).mem = t.mem := by
    induction slots generalizing t with
    | nil => rfl
    | cons slot tail ih => exact ih (loadWord t (s.reg 2#5) s.mem slot)
  have writtenMemory : (restoredWords s).mem = s.mem := preserve saved.zipIdx s
  have projected : (afterFrame s).mem = (restoredWords s).mem :=
    frame_projection (restoredWords s) (s.reg 2#5 + 176#64) (s.mem.read64 (s.reg 2#5 + 64#64) &&& (-2#64))
  exact projected.trans writtenMemory

theorem after_frame_status (s : CPU) : (afterFrame s).reg 10#5 = s.reg 10#5 := by
  simp (config := { decide := true }) [afterFrame, restoredWords, saved, loadWord, CPU.reg, CPU.put]

def savedReg (i : Fin 13) : Reg := saved[i.val]?.getD 0#5

theorem saved_register_restored (s : CPU) (i : Fin 13) :
    (afterFrame s).reg (savedReg i) = s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i.val)) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> simp (config := {decide := true}) [afterFrame, restoredWords, savedReg,
    saved, loadWord, CPU.reg, CPU.put]

theorem restored_stack (s : CPU) : (afterFrame s).reg 2#5 = s.reg 2#5 + 176#64 := by
  unfold afterFrame
  change ((restoredWords s).put 2#5 _).reg 2#5 = _
  simp (config := {decide := true})

theorem frame_held (s : CPU) (i : Fin 13) :
    i.val < 13 ∧ savedReg i ≠ 2#5 := by
  have allowed : ∀ j : Fin 13, savedReg j ≠ 2#5 := by decide +kernel
  exact ⟨i.isLt, allowed i⟩

end Crypto.Kzg.ShiftVals.RISCV64.Frame
