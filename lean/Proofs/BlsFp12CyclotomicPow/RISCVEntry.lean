import Proofs.BlsFp12CyclotomicPow.RISCVInvocation
import Proofs.BlsFp12CyclotomicPow.RISCVCopy

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction Branch Width reg_put reg_zero memory_put)
open Crypto.Baseline
open Crypto.BlsFp12Mul (whole)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_execution)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def saveFrame : List Op := (callerEnter 0).map .core
def restoreFrame : List Op := (callerLeave 0).map .core
def captureArgs : List Op :=
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.load .double 19 12 0) 4]
def capture : List Op := saveFrame ++ captureArgs
def publicBranch : Op := scalar (.branch .ne 19 0 88#64) 4

def zeroArgs : List Op :=
  [scalar (.auipc 29 0x5000#64) 4, scalar (.addi 29 29 0x2b0#64) 4,
    scalar (.addi 29 29 56#64) 4, scalar (.add 30 0 9) 2, scalar (.addi 7 0 6#64) 2]
def zeroTailArgs : List Op := [scalar (.addi 30 9 48#64) 4, scalar (.addi 7 0 66#64) 4]
def positiveArgs : List Op := [scalar (.add 29 0 18) 2, scalar (.add 30 0 9) 2, scalar (.addi 7 0 72#64) 4]
def seekArgs : List Op := [scalar (.addi 20 0 63#64) 4]
def squareArgs : List Op := [scalar (.add 10 0 9) 2, scalar (.add 11 0 9) 2]
def multiplyArgs : List Op := squareArgs ++ [scalar (.add 12 0 18) 2]

theorem wrapper_sites :
    fragment 0 capture = true ∧ decodeAt 0x24 = some publicBranch ∧
      fragment 0x28 zeroArgs = true ∧ fragment 0x4a zeroTailArgs = true ∧
      fragment 0x5e restoreFrame = true ∧ fragment 0x7c positiveArgs = true ∧
      fragment 0x96 seekArgs = true ∧ fragment 0xac squareArgs = true ∧
      fragment 0xc0 multiplyArgs = true ∧ fragment 0xd0 restoreFrame = true := by
  decide +kernel

theorem execute_core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    execute (ops.map .core) s = Crypto.Poly1305.RISCV64.execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i more ih => exact ih (i.step s)

def savedMemory (s : CPU) :=
  writeWords s.mem (savedArea s).base (fun i => s.reg (frameSlot i).register) 13

structure Pointers (start now : CPU) : Prop where
  dst : now.reg 9#5 = (resultRegion start).base
  src : now.reg 18#5 = (baseRegion start).base
  exponent : now.reg 19#5 = exponent start
  sp : now.reg 2#5 = (savedArea start).base

theorem save_effect (s : CPU) :
    let out := execute saveFrame s
    out.regs = (s.put 2#5 (savedArea s).base).regs ∧ out.pc = s.pc + 28#64 ∧ out.mem = savedMemory s := by
  simp only [saveFrame, execute_core, savedMemory, savedArea_base]
  exact caller_enter_execution s 0

theorem savedArea_valid {base : Addr} (c : Invocation base) : (savedArea c.cpu).Valid :=
  slice_valid _ 2528 112 c.stackValid (by change 2528 + 112 ≤ 2640; decide) (by decide)

theorem savedArea_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (savedArea c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 2528 112 c.stackValid (by change 2528 + 112 ≤ 2640; decide) (by decide) p

theorem saved_outside {base : Addr} (c : Invocation base) (p : Addr)
    (away : ¬(savedArea c.cpu).Contains p) : (savedMemory c.cpu).cells p = c.cpu.mem.cells p := by
  apply writeWords_outside
  have delta := caller_outside_delta _ (savedArea_valid c) p away
  change 112 ≤ _ at delta
  omega

theorem saved_exponent {base : Addr} (c : Invocation base) :
    (savedMemory c.cpu).read64 (exponentRegion c.cpu).base = exponent c.cpu := by
  apply read64_eq_of_cells
  intro j
  apply saved_outside
  intro inSpill
  exact c.stackExponent _ ⟨savedArea_inside c _ inSpill,
    caller_region_contains_offset _ c.exponentValid j.val j.isLt⟩

theorem capture_effect {base : Addr} (c : Invocation base) :
    let out := execute capture c.cpu
    Pointers c.cpu out ∧ out.pc = c.cpu.pc + 36#64 ∧ out.mem = savedMemory c.cpu := by
  let mid := execute saveFrame c.cpu
  have eff := save_effect c.cpu
  have reg (r : Reg) : mid.reg r = (c.cpu.put 2#5 (savedArea c.cpu).base).reg r := by
    unfold CPU.reg
    rw [eff.1]
  rw [capture, execute_append]
  change Pointers c.cpu (execute captureArgs mid) ∧ _ ∧ _
  have shape : execute captureArgs mid =
      (((((mid.advance 2).put 9#5 (mid.reg 10#5)).advance 2).put 18#5 (mid.reg 11#5)).advance 4).put
        19#5 (mid.mem.read64 (mid.reg 12#5)) := by
    simp (config := {decide := true}) [captureArgs, execute, Instruction.step, Width.load, CPU.reg,
      CPU.put, CPU.advance, BitVec.add_assoc, show mid.reg 0#5 = 0#64 from reg_zero mid]
  change Pointers c.cpu (execute captureArgs mid) ∧ (execute captureArgs mid).pc = _ ∧ (execute captureArgs mid).mem = _
  rw [shape]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, eff.2.2⟩
  · simp (config := {decide := true}) [reg_put, Crypto.RISCV64.reg_advance, reg, resultRegion, whole]
  · simp (config := {decide := true}) [reg_put, Crypto.RISCV64.reg_advance, reg, baseRegion, whole]
  · simp only [reg_put, if_false]
    have addr : mid.reg 12#5 = (exponentRegion c.cpu).base := by
      simp (config := {decide := true}) [reg, reg_put, exponentRegion]
    change mid.mem.read64 (mid.reg 12#5) = _
    rw [eff.2.2, addr, saved_exponent c]
  · simp (config := {decide := true}) [reg_put, Crypto.RISCV64.reg_advance, reg]
  · have pc : mid.pc = c.cpu.pc + 28#64 := eff.2.1
    change mid.pc + 2#64 + 2#64 + 4#64 = _
    rw [pc]
    bv_omega

end Crypto.BlsFp12CyclotomicPow.RISCV64
