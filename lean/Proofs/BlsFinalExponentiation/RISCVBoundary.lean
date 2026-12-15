import Proofs.BlsFinalExponentiation.RISCVInvocation

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (BorrowScope)
open Crypto.AES128CTR.RISCV64 (observations runDecoded DataGrants)
open Crypto.Poly1305.RISCV64 (callerEnter savedBase)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked publicPath)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment fragment_replay)

def prologue : List RVOp := (callerEnter 0).map .core
def allocate := prologue.take 1
def spill := prologue.drop 1
def probe := capacity.take 3
def testSize := (capacity.drop 3).take 1
def short := (capture.drop 18).take 2
def setupArgs := capture.drop 20
def reload := leave.take 13
def finish := leave.drop 13

theorem wrapper_checks :
    checkFragment riscvInstructions 0 allocate = true ∧
    checkFragment riscvInstructions 2 spill = true ∧
    checkFragment riscvInstructions 28 probe = true ∧
    checkFragment riscvInstructions 38 testSize = true ∧
    checkFragment riscvInstructions 310 reload = true ∧
    checkFragment riscvInstructions 336 finish = true := by decide +kernel

theorem wrapper_windows :
    sizedPhaseChecked 112 [] [] allocate = true ∧
    sizedPhaseChecked 112 [] [2] spill = true ∧
    sizedPhaseChecked 8 [11] [] probe = true ∧
    sizedPhaseChecked 112 [] [] testSize = true ∧
    sizedPhaseChecked 112 [] [] short = true ∧
    sizedPhaseChecked 112 [] [] setupArgs = true ∧
    sizedPhaseChecked 112 [2] [] reload = true ∧
    sizedPhaseChecked 112 [] [] finish = true := by decide +kernel

theorem public_checks :
    publicPath allocate = true ∧ publicPath spill = true ∧ publicPath probe = true ∧
    publicPath testSize = true ∧ publicPath short = true ∧ publicPath setupArgs = true ∧
    publicPath reload = true ∧ publicPath finish = true := by decide +kernel

def trace (ops : List RVOp) (s : CPU) := nativeEvents (observations ops s)

theorem Placed.part {start s : CPU} {a : BorrowScope} {ops : List RVOp} {off : Nat}
    (h : Placed start s.mem) (check : checkFragment riscvInstructions off ops = true)
    (pc : s.pc = start.pc + BitVec.ofNat 64 off) (data : DataGrants ops s) :
    Path start a s (trace ops s) (runDecoded ops s) :=
  .wrapper (h.loaded .wrapper) (h.place .wrapper).executable
    (fragment_replay check pc (h.loaded .wrapper) h.grants data)

open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Poly1305.RISCV64 (caller_enter_execution)
open Crypto.AES128CTR.RISCV64 (run_core run_append observations_append)

def saved (s : CPU) := runDecoded prologue s

variable {base : Addr}

theorem Invocation.saveValid (c : Invocation base) : (saves c.cpu).Valid :=
  stackRegion_valid _ _ ((by decide : 112 ≤ 3840).trans c.entry.available)

theorem saved_mem (s : CPU) :
    (saved s).mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13 := by
  rw [saved,prologue,run_core]
  exact (caller_enter_execution s 0).2.2

theorem Invocation.outside (c : Invocation base) (p : Addr) (away : ¬(saves c.cpu).Contains p) :
    (saved c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [saved_mem]
  exact writeWords_outside _ _ _ _ _ (Nat.le_trans (by decide : 8 * 13 ≤ 112)
    (caller_outside_delta _ c.saveValid p away))

theorem saved_reg (s : CPU) (r : Crypto.RISCV64.Reg) (other : r ≠ 2#5) :
    (saved s).reg r = s.reg r := by
  rw [saved,prologue,run_core]
  have eq := (caller_enter_execution s 0).1
  change (Crypto.Poly1305.RISCV64.execute (callerEnter 0) s).regs = _ at eq
  unfold CPU.reg
  rw [eq]
  change (s.put 2#5 _).reg r = s.reg r
  rw [Crypto.RISCV64.reg_put,if_neg other]
  split
  · rename_i h
    rw [h, Crypto.RISCV64.reg_zero]
  · rfl

theorem saved_sp (s : CPU) : (saved s).reg 2#5 = savedBase s := by
  rw [saved,prologue,run_core]
  have eq := (caller_enter_execution s 0).1
  change (Crypto.Poly1305.RISCV64.execute (callerEnter 0) s).regs = _ at eq
  unfold CPU.reg
  rw [eq]
  change (s.put 2#5 _).reg 2#5 = savedBase s
  rw [Crypto.RISCV64.reg_put,if_neg (by decide),if_pos rfl]
  rfl

theorem saved_pc (s : CPU) : (saved s).pc = s.pc + 28#64 := by
  rw [saved,prologue,run_core]
  exact (caller_enter_execution s 0).2.1

end Crypto.BlsFinalExponentiation.RISCV64
