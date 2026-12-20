import Proofs.BlsFp2NegLegacy.RISCVLinked
import Proofs.BlsFp2Add.RISCVRun

namespace Crypto.BlsFp2NegLegacy.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop runCopy)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_append runDecoded run_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.Poly1305.RISCV64 (callerLeave savedBase)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp2Add.RISCV64 (no_windows)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def allocate := enter.take 1
def spills := enter.drop 1
def loads := ((callerLeave 48).map Op.core).take 13
def finish := ((callerLeave 48).map Op.core).drop 13
def copyData := copyLoop.take 2
def copyControl := copyLoop.drop 2

theorem copy_parts : copyLoop = copyData ++ copyControl := by decide +kernel

open Crypto.BlsFp2MulNr.RISCV64 (temporary input output copy_prefix_effect)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (entry_grants genericCode checked_image)

def phaseOffset (high : Bool) : Nat := if high then 64 else 32
def copyOffset (high : Bool) : Nat := if high then 72 else 38
def jumpOffset (high : Bool) : Nat := if high then 96 else 60

theorem copy_checks (high : Bool) :
    checkFragment riscvInstructions (copyOffset high) copyData = true ∧
    checkFragment riscvInstructions (copyOffset high + 8) copyControl = true ∧
    sizedPhaseChecked 8 [29] [30] copyData = true ∧
    sizedPhaseChecked 160 [] [] copyControl = true := by cases high <;> decide +kernel

theorem phase_checks (high : Bool) :
    checkFragment riscvInstructions (phaseOffset high) (setupCopy high) = true ∧
    checkFragment riscvInstructions (copyOffset high + 18) (setupCall high) = true ∧
    checkFragment riscvInstructions (jumpOffset high) [call (site high)] = true ∧
    sizedPhaseChecked 112 [] [] (setupCopy high) = true ∧
    sizedPhaseChecked 112 [] [] (setupCall high) = true ∧
    sizedPhaseChecked 112 [] [] [call (site high)] = true := by cases high <;> decide +kernel

theorem layout :
    checkFragment riscvInstructions 0 allocate = true ∧
    checkFragment riscvInstructions 2 spills = true ∧
    checkFragment riscvInstructions 100 loads = true ∧
    checkFragment riscvInstructions 126 finish = true := by decide +kernel

theorem access_checks :
    sizedPhaseChecked 160 [] [] allocate = true ∧
    sizedPhaseChecked 160 [] [2] spills = true ∧
    sizedPhaseChecked 160 [2] [] loads = true ∧
    sizedPhaseChecked 160 [] [] finish = true := by decide +kernel

theorem allocated_registers (s : CPU) :
    (runDecoded allocate s).pc = s.pc + 2#64 ∧ (runDecoded allocate s).reg 2#5 = temporary s := by
  simp (config := {decide := true}) [allocate, enter, List.map_append, runDecoded, temporary,
    Crypto.Poly1305.RISCV64.callerEnter, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.sub_eq_add_neg]

theorem start_path (s : CPU) (placed : Placed s s) (allowed : Permissions s s) :
    Path s s (observations enter s) (entered s) := by
  have pc : s.pc = Image.addr s .wrapper + BitVec.ofNat 64 0 := by simp [Image.addr]
  have head := Path.one placed .wrapper layout.1 pc (no_windows access_checks.1)
  let allocated := runDecoded allocate s
  have rights := head.keeps_permissions allowed
  have windows : SizedWindows 160 [] [2] allocated := by
    refine ⟨by simp, ?_⟩
    intro r member off aligned room
    have one : r = 2#5 := by simpa using member
    subst r
    rw [show allocated.reg 2#5 = temporary s from (allocated_registers s).2]
    exact rights.stackWrite off aligned room
  have middle := Path.one (head.keeps_placed placed) .wrapper layout.2.1
    (allocated_registers s).1 (sized_phase_grants windows access_checks.2.1)
  unfold entered
  rw [show enter = allocate ++ spills by decide +kernel, observations_append, run_append]
  exact head.append middle

def loopObservations (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => loopObservations s n ++ observations copyLoop (runCopy s n)

def atCopy (high : Bool) (u : CPU) := runDecoded (setupCopy high) u

structure CopyReady (s : CPU) (high : Bool) (v : CPU) : Prop where
  source : Crypto.BlsFp12Conjugate.RISCV64.source v = input s + offset high
  target : Crypto.BlsFp12Conjugate.RISCV64.target v = temporary s
  cursor : v.pc = s.pc + BitVec.ofNat 64 (copyOffset high)
  count : v.reg 7#5 = 6#64
  scratch : (block (Crypto.BlsFp12Conjugate.RISCV64.target v)).Valid
  inputValid : (block (Crypto.BlsFp12Conjugate.RISCV64.source v)).Valid
  separate : (block (Crypto.BlsFp12Conjugate.RISCV64.target v)).Disjoint
    (block (Crypto.BlsFp12Conjugate.RISCV64.source v))

theorem copy_ready {s u : CPU} {high : Bool} (r : Ready s high u) :
    CopyReady s high (atCopy high u) := by
  obtain ⟨other, h⟩ := r.args
  obtain ⟨src, dst, _, pc, count, _⟩ := start_copy high u
  unfold atCopy
  refine ⟨?_, dst.trans r.sp, ?_, count, ?_, ?_, ?_⟩
  · rw [src, operand, r.src]
  · rw [pc, h.pc, BitVec.add_assoc]
    cases high <;> rfl
  · rw [dst]; exact h.scratch
  · rw [src]; exact h.input
  · rw [dst, src]; exact h.separate

def iteration {s v : CPU} {high : Bool} (p : CopyReady s high v) (n : Nat) (fits : n ≤ 6) :=
  copy_prefix_effect v p.count p.scratch p.inputValid (.inr p.separate) n fits

theorem copy_path {s v : CPU} {high : Bool} (p : CopyReady s high v)
    (placed : Placed s v) (allowed : Permissions s v) (n : Nat) (fits : n ≤ 6) :
    Path s v (loopObservations v n) (runCopy v n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have previous := ih (by omega)
    let curr := runCopy v n
    have effect := iteration p n (by omega)
    have rights : Permissions s curr := previous.keeps_permissions allowed
    have atLoop : curr.pc = s.pc + BitVec.ofNat 64 (copyOffset high) := by
      rw [show curr.pc = _ from effect.pc, if_neg (by omega : n ≠ 6), p.cursor]
    have span : SizedWindows 8 [29] [30] curr := by
      constructor
      · intro r member off aligned room
        have reg : r = 29#5 := by simpa using member
        subst r
        have cursor : curr.reg 29#5 = input s + offset high + BitVec.ofNat 64 (8*n) :=
          effect.src.trans (congrArg (· + BitVec.ofNat 64 (8*n)) p.source)
        rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
        cases high
        · rw [show offset false = 0#64 from rfl, BitVec.add_zero]
          exact rights.left _ (by omega) (by change 8*n+off+8 ≤ 96; omega)
        · rw [show offset true = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact rights.left _ (by omega) (by change 48+(8*n+off)+8 ≤ 96; omega)
      · intro r member off aligned room
        have reg : r = 30#5 := by simpa using member
        subst r
        have cursor : curr.reg 30#5 = temporary s + BitVec.ofNat 64 (8*n) :=
          effect.dst.trans (congrArg (· + BitVec.ofNat 64 (8*n)) p.target)
        rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact rights.stackWrite _ (by omega) (by change 8*n+off+8 ≤ 160; omega)
    have mapped := previous.keeps_placed placed
    have transfer := Path.one mapped .wrapper (copy_checks high).1 atLoop
      (sized_phase_grants span (copy_checks high).2.2.1)
    have atControl : (runDecoded copyData curr).pc = s.pc + BitVec.ofNat 64 (copyOffset high + 8) := by
      rw [linear_run_pc copyData curr (by decide +kernel), atLoop, BitVec.add_assoc, BitVec.ofNat_add]
      rfl
    have control := Path.one (transfer.keeps_placed mapped) .wrapper (copy_checks high).2.1 atControl
      (no_windows (copy_checks high).2.2.2)
    have single := transfer.append control
    change Path s v (loopObservations v n ++ observations copyLoop curr) (runDecoded copyLoop curr)
    rw [copy_parts, observations_append, run_append]
    exact previous.append single

end Crypto.BlsFp2NegLegacy.RISCV64
