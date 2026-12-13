import Proofs.BlsPsi.RISCVFragments
import Proofs.BlsPsi2.RISCVSetup

namespace Crypto.BlsPsi.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_advance reg_write reg_zero pc_put pc_write pc_advance
  memory_put memory_write memory_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsPsi2.RISCVScalar (addImmediate savedSlots savePacket writeSaves step_addi step_store storeSlot)
open Crypto.BlsPsi2.RISCV64 (moveReg loadImmediate move_effect immediate_effect)

def psiSavedSlots : List (Addr × Reg) := savedSlots.map fun (offset,reg) => (offset+96#64,reg)
def pushFrame : List Op := [addImmediate 2 2 (-400#64) 2] ++ savePacket psiSavedSlots
def scanArgs : List Op := [moveReg 18 10,moveReg 9 11,addImmediate 29 18 192 4,loadImmediate 7 12,loadImmediate 5 0]

theorem frame_code : checkFragment riscvInstructions 0 pushFrame = true := by decide +kernel
theorem scan_args_code : checkFragment riscvInstructions 28 scanArgs = true := by decide +kernel

set_option maxRecDepth 14000 in
theorem scan_arguments (s : CPU) :
    let t := runDecoded scanArgs s
    t.pc = s.pc+12#64 ∧ t.mem = s.mem ∧ t.reg 18 = s.reg 10 ∧ t.reg 9 = s.reg 11 ∧ t.reg 2 = s.reg 2 ∧
      t.reg 29 = s.reg 10+192#64 ∧ t.reg 7 = 12#64 ∧ t.reg 5 = 0#64 := by
  simp (config := {decide := true}) only [scanArgs,runDecoded,List.foldl_cons,List.foldl_nil,move_effect,
    immediate_effect,step_addi,reg_put,reg_advance,pc_put,pc_advance,memory_put,memory_advance,
    if_pos,if_neg,BitVec.add_assoc,true_and]
  exact ⟨rfl,rfl,trivial⟩

private theorem saves_effect (s : CPU) (slots : List (Addr × Reg)) :
    let t := runDecoded (savePacket slots) s
    (∀ r, t.reg r = s.reg r) ∧ t.pc = s.pc+BitVec.ofNat 64 (2 * slots.length) ∧
      t.mem = writeSaves s (s.reg 2) slots := by
  induction slots generalizing s with
  | nil => exact ⟨fun _ => rfl,(BitVec.add_zero s.pc).symm,rfl⟩
  | cons pair slots ih =>
    obtain ⟨off,reg⟩ := pair
    let next := (s.advance 2).write (s.mem.write64 (s.reg 2+off) (s.reg reg))
    have stable (r : Reg) : next.reg r = s.reg r := by simp [next,reg_write,reg_advance]
    have pc : next.pc = s.pc+2#64 := by simp [next,pc_write,pc_advance]
    have step : runDecoded (savePacket ((off,reg)::slots)) s = runDecoded (savePacket slots) next := by
      change runDecoded (savePacket slots) ((storeSlot reg off).step s) = _
      rw [step_store]
    obtain ⟨regs,placed,mem⟩ := ih next
    refine ⟨fun r => ?_,?_,?_⟩
    · change (runDecoded (savePacket ((off,reg)::slots)) s).reg r = _
      rw [step,regs,stable]
    · change (runDecoded (savePacket ((off,reg)::slots)) s).pc = _
      rw [step,placed,pc,BitVec.add_assoc]
      congr 1
      rw [show 2#64 = BitVec.ofNat 64 2 from rfl,
        ← BitVec.ofNat_add]
      congr 1
      simp only [List.length_cons]
      omega
    · change (runDecoded (savePacket ((off,reg)::slots)) s).mem = _
      rw [step,mem]
      unfold writeSaves
      rw [List.foldl_cons,stable]
      simp only [next,memory_write,memory_advance,stable]

structure SavedFrame (s t : CPU) : Prop where
  sp : t.reg 2 = s.reg 2-400#64
  pc : t.pc = s.pc+28#64
  mem : t.mem = writeSaves s (s.reg 2-400#64) psiSavedSlots
  stable : ∀ r, r ≠ 2 → t.reg r = s.reg r

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 14000 in
private theorem fold_saves_congr (s t : CPU) (addr : Addr) (slots : List (Addr × Reg))
    (agree : ∀ r, (∃ off, (off,r) ∈ slots) → s.reg r = t.reg r) (mem : Arm64.Memory) :
    slots.foldl (fun m (o,r) => m.write64 (addr+o) (s.reg r)) mem =
      slots.foldl (fun m (o,r) => m.write64 (addr+o) (t.reg r)) mem := by
  induction slots generalizing mem with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨o,r⟩ := pair
    simp only [List.foldl_cons]
    rw [agree r ⟨o,List.mem_cons_self⟩]
    exact ih (fun q ⟨a,hit⟩ => agree q ⟨a,List.mem_cons_of_mem _ hit⟩) _

set_option maxRecDepth 14000 in
theorem frame_effect (s : CPU) : SavedFrame s (runDecoded pushFrame s) := by
  let reserved := (s.advance 2).put 2 (s.reg 2-400#64)
  have entered : runDecoded pushFrame s = runDecoded (savePacket psiSavedSlots) reserved := by
    rw [pushFrame,run_append]
    change runDecoded (savePacket psiSavedSlots) ((addImmediate 2 2 (-400#64) 2).step s) = _
    rw [step_addi]
    have same : s.reg 2 + (-400#64) = s.reg 2 - 400#64 := (BitVec.sub_eq_add_neg _ _).symm
    exact congrArg (fun p => runDecoded (savePacket psiSavedSlots) ((s.advance 2).put 2 p)) same
  have sp : reserved.reg 2 = s.reg 2-400#64 := by
    simp (config := {decide := true}) [reserved,reg_put,reg_advance]
  have stable (r : Reg) (h : r ≠ 2) : reserved.reg r = s.reg r := by
    by_cases zero : r = 0
    · subst r; simp only [reg_zero]
    · simp only [reserved,reg_put,reg_advance]
      change (if r = (0 : Reg) then (0 : Addr) else if r = (2 : Reg) then s.reg 2 - 400#64 else s.reg r) = s.reg r
      rw [if_neg zero,if_neg h]
  obtain ⟨regs,pc,mem⟩ := saves_effect reserved psiSavedSlots
  rw [entered]
  refine ⟨(regs _).trans sp,?_,?_,fun r h => (regs r).trans (stable r h)⟩
  · rw [pc]
    change s.pc+2#64+26#64 = _
    rw [BitVec.add_assoc]
    rfl
  · rw [mem,sp]
    unfold writeSaves
    have held : reserved.mem = s.mem := rfl
    rw [held]
    apply fold_saves_congr
    intro r ⟨off,member⟩
    apply stable
    intro h
    subst r
    have p := List.all_eq_true.mp (by decide +kernel : psiSavedSlots.all (fun item => item.2 != (2 : Reg)) = true) _ member
    simp at p

end Crypto.BlsPsi.RISCV64
