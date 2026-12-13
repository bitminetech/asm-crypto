import Proofs.KzgShiftVals.RISCVLoop
import Proofs.KzgShiftVals.RISCVFrame

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (Op observations execute DataGrants dataGrants_append fragment_replay align_link)
open Crypto.P256.ModAdd.RISCV64 (readLimbs SizedWindows)
open Crypto.Kzg.ShiftVals.RISCV64.Frame (afterFrame frame_exit after_frame_memory savedReg
  frameBase frame_words reserve frame_held restoreLoads phase_grants saved_register_restored restored_stack)
open Crypto.Kzg.FrFromU64.RISCV64 (saved)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem saved_base (s : CPU) : frameBase s + 64#64 = (savedArea s).base := by
  change s.reg 2#5 - 176#64 + 64#64 = s.reg 2#5 - 112#64
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem saved_valid {base : Addr} (c : Invocation base) : (savedArea c.cpu).Valid := by
  rw [← saved_slice]
  exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (stack_valid c) (by change 144 + 112 ≤ 256; decide)

private theorem saved_word {base : Addr} {c : Invocation base} {s : CPU} (fin : LoopAt c s c.n)
    (i : Fin 13) : s.mem.read64 ((localPower c.cpu).base + BitVec.ofNat 64 (64 + 8 * i.val)) =
      c.cpu.reg (savedReg i) := by
  have position : (localPower c.cpu).base + BitVec.ofNat 64 (64 + 8 * i.val) =
      (savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show (localPower c.cpu).base + 64#64 = _ from saved_base c.cpu]
  have stored := (enter_fields c.cpu).memory
  have original : s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (entered c.cpu).mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply fin.stackSaved
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (saved_valid c) _ (by
      change 8 * i.val + j.val < 112
      have := i.isLt
      have := j.isLt
      omega)
  rw [position, original, stored, frame_words, saved_base, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  change (c.cpu.put 2#5 (frameBase c.cpu)).reg (savedReg i) = _
  have nonzero : savedReg i ≠ 0#5 := (show ∀ j : Fin 13, savedReg j ≠ 0#5 by decide +kernel) i
  rw [Crypto.RISCV64.reg_put]
  simp only [show savedReg i ≠ (0 : Reg) from nonzero, if_false, (frame_held c.cpu i).2]

def clearStatus : Op := scalar (.addi 10 0 0) 2

def returnOps : List Op := clearStatus :: shiftEpilogue

def cleared (s : CPU) : CPU := clearStatus.step s

theorem clear_effect (s : CPU) : cleared s = (s.put 10#5 0#64).advance 2 := by
  simp [cleared, clearStatus, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  rw [show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  rfl

private theorem return_data {base : Addr} {c : Invocation base} {s : CPU} (fin : LoopAt c s c.n) :
    DataGrants shiftEpilogue (cleared (tested s)) := by
  have sp : (cleared (tested s)).reg 2#5 = (localPower c.cpu).base := by
    rw [clear_effect, Crypto.RISCV64.reg_advance]
    simp (config := { decide := true }) only [Crypto.RISCV64.reg_put, if_false]
    rw [test_effect, Crypto.RISCV64.reg_advance]
    exact fin.stack
  have aligned : (localPower c.cpu).base.toNat % 8 = 0 := by have := aligned_frame c; omega
  have windows : SizedWindows 176 [2#5] [] (cleared (tested s)) := by
    refine ⟨?_, by simp⟩
    intro r member off mul fit
    have eq : r = 2#5 := by simpa using member
    subst r
    rw [sp]
    exact read_window (cleared (tested s)) (localFrame c.cpu) (frame_valid c) aligned
      (fun p h => by rw [show (cleared (tested s)).mem = (tested s).mem from rfl, branch_memory]; exact fin.memory.readings p 1 (c.stackRead p (frame_inside c p h)))
      off mul fit
  have shape : shiftEpilogue = restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 176) 2, scalar .ret 2] := by decide +kernel
  rw [shape, dataGrants_append]
  exact ⟨phase_grants windows (by decide +kernel), ⟨rfl, rfl, trivial⟩⟩

def returned (s : CPU) : CPU := afterFrame (cleared (tested s))

structure Returned {base : Addr} (c : Invocation base) (s t : CPU) : Prop where
  pc : t.pc = c.cpu.reg 1#5
  stack : t.reg 2#5 = c.cpu.reg 2#5
  savedRegs : ∀ i : Fin 13, t.reg (savedReg i) = c.cpu.reg (savedReg i)
  zero : t.reg 10#5 = 0#64
  memory : t.mem = s.mem

def finishTrace (s : CPU) : List (List Access) :=
  observations testIndex s ++ observations returnOps (tested s)

private theorem return_exec (s : CPU) : execute returnOps (tested s) = returned s := by
  have shape : returnOps = [clearStatus] ++ shiftEpilogue := rfl
  have clearedState : execute [clearStatus] (tested s) = cleared (tested s) := rfl
  rw [shape, execute_append, clearedState, frame_exit]
  rfl

attribute [local irreducible] execute afterFrame returned

theorem finish_linked {base : Addr} {c : Invocation base} {s : CPU} (fin : LoopAt c s c.n) :
    (finishTrace s).length = 17 ∧ Path base s (finishTrace s) (returned s) ∧ Returned c s (returned s) := by
  obtain ⟨test, pc⟩ := checked_branch fin
  rw [if_pos rfl] at pc
  have code := test.keeps_code (fin.executable .shift) (fin.loaded .shift)
  have data : DataGrants returnOps (tested s) := ⟨rfl, return_data fin⟩
  have certified : Crypto.Poly1305.RISCV64.checkFragment riscvInstructions 0x9e returnOps = true :=
    fragments_checked.2.2.2.2.2.2
  obtain ⟨after, replay⟩ := fragment_replay certified pc code.2 code.1 data
  have canonical := replay.observations_eq
  rw [return_exec s] at replay
  have sp : (tested s).reg 2#5 = (localPower c.cpu).base := by
    rw [test_effect, Crypto.RISCV64.reg_advance]
    exact fin.stack
  have stack : (cleared (tested s)).reg 2#5 = (localPower c.cpu).base := by
    rw [clear_effect, Crypto.RISCV64.reg_advance]
    simpa (config := { decide := true }) only [Crypto.RISCV64.reg_put, if_false] using sp
  have memory : (cleared (tested s)).mem = s.mem := by rw [clear_effect]; exact branch_memory s
  refine ⟨?_, test.append (canonical ▸ Path.single .shift replay), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [finishTrace, ← canonical, List.length_append, replay.event_count]
    rfl
  · unfold returned afterFrame
    change (cleared (tested s)).mem.read64 ((cleared (tested s)).reg 2#5 + 64#64) &&& (-2#64) = _
    have saved : s.mem.read64 ((localPower c.cpu).base + 64#64) = c.cpu.reg 1#5 := saved_word fin 0
    rw [stack, memory, saved]
    exact align_link _ c.returnAlign
  · rw [returned, restored_stack, stack]
    exact BitVec.sub_add_cancel _ _
  · intro i
    rw [returned, saved_register_restored, stack, memory]
    exact saved_word fin i
  · unfold returned
    rw [Frame.after_frame_status, clear_effect]
    simp
  · unfold returned
    exact (after_frame_memory (cleared (tested s))).trans memory

end Crypto.Kzg.ShiftVals.RISCV64
