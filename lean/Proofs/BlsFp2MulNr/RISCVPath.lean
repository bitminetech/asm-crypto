import Proofs.BlsFp2MulNr.RISCVReturn
import Proofs.BlsFp2Add.RISCVRun

namespace Crypto.BlsFp2MulNr.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop runCopy)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_append runDecoded run_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.Poly1305.RISCV64 (callerLeave savedBase)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp2Add.RISCV64 (no_windows)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def allocate := beforeSub.take 1
def spills := beforeSub.drop 1
def loads := ((callerLeave 48).map Op.core).take 13
def finish := ((callerLeave 48).map Op.core).drop 13
def copyData := copyLoop.take 2
def copyControl := copyLoop.drop 2

theorem copy_parts : copyLoop = copyData ++ copyControl := by decide +kernel

theorem copy_checks :
    checkFragment riscvInstructions 64 copyData = true ∧
    checkFragment riscvInstructions 72 copyControl = true ∧
    sizedPhaseChecked 8 [29] [30] copyData = true ∧
    sizedPhaseChecked 160 [] [] copyControl = true := by decide +kernel

theorem layout :
    checkFragment riscvInstructions 0 allocate = true ∧
    checkFragment riscvInstructions 2 spills = true ∧
    checkFragment riscvInstructions 40 [subtractCall] = true ∧
    checkFragment riscvInstructions 44 beforeAdd = true ∧
    checkFragment riscvInstructions 54 [additionCall] = true ∧
    checkFragment riscvInstructions 58 copyStart = true ∧
    checkFragment riscvInstructions 82 loads = true ∧
    checkFragment riscvInstructions 108 finish = true := by decide +kernel

theorem access_checks :
    sizedPhaseChecked 160 [] [] allocate = true ∧
    sizedPhaseChecked 160 [] [2] spills = true ∧
    sizedPhaseChecked 160 [] [] [subtractCall] = true ∧
    sizedPhaseChecked 160 [] [] beforeAdd = true ∧
    sizedPhaseChecked 160 [] [] [additionCall] = true ∧
    sizedPhaseChecked 160 [] [] copyStart = true ∧
    sizedPhaseChecked 160 [2] [] loads = true ∧
    sizedPhaseChecked 160 [] [] finish = true := by decide +kernel

theorem allocated_registers (s : CPU) :
    (runDecoded allocate s).pc = s.pc + 2#64 ∧ (runDecoded allocate s).reg 2#5 = temporary s := by
  simp (config := {decide := true}) [allocate, beforeSub, runDecoded, temporary,
    Crypto.Poly1305.RISCV64.callerEnter, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.sub_eq_add_neg]

private theorem start_path (s : CPU) (placed : Placed s s) (allowed : Permissions s s) :
    Path s s (observations beforeSub s) (subArgs s) := by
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
  unfold subArgs
  rw [show beforeSub = allocate ++ spills by decide +kernel, observations_append, run_append]
  exact head.append middle

def loopObservations (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => loopObservations s n ++ observations copyLoop (runCopy s n)

section
attribute [local irreducible] atCopy

private theorem copy_path (s : CPU) (b : Boundary s) (p : CopyReady s)
    (placed : Placed s (atCopy s)) (allowed : Permissions s (atCopy s)) (n : Nat) (fits : n ≤ 6) :
    Path s (atCopy s) (loopObservations (atCopy s) n) (runCopy (atCopy s) n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have previous := ih (by omega)
    let curr := runCopy (atCopy s) n
    have run := iteration s b p n (by omega)
    have rights : Permissions s curr := previous.keeps_permissions allowed
    have atLoop : curr.pc = s.pc + 64#64 := by
      rw [show curr.pc = _ from run.pc, if_neg (by omega : n ≠ 6), p.cursor]
    have span : SizedWindows 8 [29] [30] curr := by
      constructor
      · intro r member off aligned room
        have reg : r = 29#5 := by simpa using member
        subst r
        have cursor : curr.reg 29#5  = temporary s + BitVec.ofNat 64 (8*n) := run.src.trans (congrArg (· + BitVec.ofNat 64 (8*n)) p.source)
        rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact rights.stackRead _ (by omega) (by change 8*n+off+8 ≤ 160; omega)
      · intro r member off aligned room
        have reg : r = 30#5 := by simpa using member
        subst r
        have cursor : curr.reg 30#5 = output s + BitVec.ofNat 64 (8*n) := run.dst.trans (congrArg (· + BitVec.ofNat 64 (8*n)) p.target)
        rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact rights.result _ (by omega) (by change 8*n+off+8 ≤ 96; omega)
    have mapped := previous.keeps_placed placed
    have transfer := Path.one mapped .wrapper copy_checks.1 atLoop
      (sized_phase_grants span copy_checks.2.2.1)
    have atControl : (runDecoded copyData curr).pc = s.pc + 72#64 := by
      rw [linear_run_pc copyData curr (by decide +kernel), atLoop, BitVec.add_assoc]
      rfl
    have control := Path.one (transfer.keeps_placed mapped) .wrapper copy_checks.2.1 atControl
      (no_windows copy_checks.2.2.2)
    have single := transfer.append control
    change Path s (atCopy s)
      (loopObservations (atCopy s) n ++ observations copyLoop curr) (runDecoded copyLoop curr)
    rw [copy_parts, observations_append, run_append]
    exact previous.append single

end

private theorem read_high {s u : CPU} (rights : Permissions s u) :
    ReadWindow (field (input s + 48#64)) u.mem := by
  intro off aligned fit
  change (Access.read (input s + 48#64 + BitVec.ofNat 64 off) .double).permitted u.mem = true
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
  exact rights.left _ (by omega) (by change off+8 ≤ 48 at fit; change 48+off+8 ≤ 96; omega)

private theorem write_high {s u : CPU} (rights : Permissions s u) :
    WriteWindow (field (output s + 48#64)) u.mem := by
  intro off aligned fit
  change (Access.write (output s + 48#64 + BitVec.ofNat 64 off) .double).permitted u.mem = true
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
  exact rights.result _ (by omega) (by change off+8 ≤ 48 at fit; change 48+off+8 ≤ 96; omega)

private theorem sub_grants (s : CPU) (p : Prepared s (subArgs s)) (rights : Permissions s (subEntry s)) :
    Crypto.BlsFpSub.RISCV64.CallGrants (subEntry s) := by
  have target : (subEntry s).reg 10#5 = temporary s := (call_register .difference _ _ (by decide)).trans p.target
  have low : (subEntry s).reg 11#5 = input s := (call_register .difference _ _ (by decide)).trans p.left
  have high : (subEntry s).reg 12#5 = input s + 48#64 := (call_register .difference _ _ (by decide)).trans p.right
  have pool : Crypto.BlsFpSub.RISCV64.constantAddr (subEntry s).pc = (constants s).base := by
    rw [show (subEntry s).pc = CallSite.callee .difference s.pc from call_pc .difference _ _ p.pc]
    rfl
  constructor
  · intro off aligned fit
    rw [low]
    exact rights.left off aligned (by change off+8 ≤ 96; omega)
  · intro off aligned fit
    rw [high]
    exact read_high rights off aligned fit
  · intro off aligned fit
    rw [pool]
    exact rights.table off aligned fit
  · intro off aligned fit
    rw [target]
    exact rights.stackWrite off aligned (by change off+8 ≤ 160; omega)

private theorem add_grants (s : CPU) (f : Subtracted s) (rights : Permissions s (addEntry s)) :
    Crypto.BlsFpAdd.RISCV64.CallGrants (addEntry s) := by
  have p : SumArgs (afterSub s) (addArgs s) := sum_args _
  have site : (addArgs s).pc = s.pc + 54#64 := by rw [p.pc, f.pc, BitVec.add_assoc]; rfl
  have low : (addEntry s).reg 11#5 = input s :=
    (call_register .sum _ _ (by decide)).trans (p.left.trans f.savedSrc)
  have high : (addEntry s).reg 12#5 = input s + 48#64 :=
    (call_register .sum _ _ (by decide)).trans (p.right.trans (congrArg (· + 48#64) f.savedSrc))
  have target : (addEntry s).reg 10#5 = output s + 48#64 :=
    (call_register .sum _ _ (by decide)).trans (p.target.trans (congrArg (· + 48#64) f.savedDst))
  have pool : Crypto.BlsFpAdd.RISCV64.constantAddr (addEntry s).pc = (constants s).base := by
    change (addEntry s).pc + BitVec.ofNat 64 Crypto.BlsFpAdd.riscvModulusOffset = _
    rw [show (addEntry s).pc = CallSite.callee .sum s.pc from call_pc .sum _ _ site,
      constants, CallSite.callee, CallSite.callee, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  constructor
  · intro off aligned fit
    rw [low]
    exact rights.left off aligned (by change off+8 ≤ 96; omega)
  · intro off aligned fit
    rw [high]
    exact read_high rights off aligned fit
  · intro off aligned fit
    rw [pool]
    exact rights.table off aligned fit
  · intro off aligned fit
    rw [target]
    exact write_high rights off aligned fit

def tailCode := (callerLeave 48).map Op.core

def observation (s : CPU) : List (List Access) :=
  observations beforeSub s ++ observations [subtractCall] (subArgs s) ++
    observations Crypto.BlsFpSub.RISCV64.code (subEntry s) ++ observations beforeAdd (afterSub s) ++
    observations [additionCall] (addArgs s) ++ observations Crypto.BlsFpAdd.RISCV64.code (addEntry s) ++
    observations copyStart (afterAdd s) ++ loopObservations (atCopy s) 6 ++ observations tailCode (afterCopy s)

set_option maxHeartbeats 6500000 in
theorem run (s : CPU) (b : Boundary s) (placed : Placed s s) (allowed : Permissions s s) :
    Path s s (observation s) (complete s) := by
  have p : Prepared s (subArgs s) := prepared s
  have sub := subtract_effect s b
  have add := add_effect s b sub
  have ready := ready_copy s add
  have copied := copy_effect s b ready
  have first := start_path s placed allowed
  have jump₁ := Path.one (first.keeps_placed placed) .wrapper layout.2.2.1 p.pc (no_windows access_checks.2.2.1)
  have throughJump₁ : Path s s _ (subEntry s) := first.append jump₁
  have atSub : (subEntry s).pc = Image.subtract.addr s + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]
    exact call_pc .difference _ _ p.pc
  have subtract := Path.one (throughJump₁.keeps_placed placed) .subtract Crypto.BlsFpSub.RISCV64.checked_image
    atSub (Crypto.BlsFpSub.RISCV64.call_grants (sub_grants s p (throughJump₁.keeps_permissions allowed)))
  have throughSub : Path s s _ (afterSub s) := throughJump₁.append subtract
  have args := Path.one (throughSub.keeps_placed placed) .wrapper layout.2.2.2.1 sub.pc (no_windows access_checks.2.2.2.1)
  have throughArgs : Path s s _ (addArgs s) := throughSub.append args
  have addSetup : SumArgs (afterSub s) (addArgs s) := sum_args _
  have site : (addArgs s).pc = s.pc + 54#64 := by rw [addSetup.pc, sub.pc, BitVec.add_assoc]; rfl
  have jump₂ := Path.one (throughArgs.keeps_placed placed) .wrapper layout.2.2.2.2.1 site (no_windows access_checks.2.2.2.2.1)
  have throughJump₂ : Path s s _ (addEntry s) := throughArgs.append jump₂
  have atAdd : (addEntry s).pc = Image.addition.addr s + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]
    exact call_pc .sum _ _ site
  have addition := Path.one (throughJump₂.keeps_placed placed) .addition Crypto.BlsFpAdd.RISCV64.checked_image atAdd
    (Crypto.BlsFpAdd.RISCV64.call_grants (add_grants s sub (throughJump₂.keeps_permissions allowed)))
  have throughAdd : Path s s _ (afterAdd s) := throughJump₂.append addition
  have startCopy := Path.one (throughAdd.keeps_placed placed) .wrapper layout.2.2.2.2.2.1 add.pc
    (no_windows access_checks.2.2.2.2.2.1)
  have throughSetup : Path s s _ (atCopy s) := throughAdd.append startCopy
  have loop := copy_path s b ready (throughSetup.keeps_placed placed) (throughSetup.keeps_permissions allowed) 6 (by decide)
  have throughCopy : Path s s _ (afterCopy s) := throughSetup.append loop
  have rights := throughCopy.keeps_permissions allowed
  have windows : SizedWindows 160 [2] [] (afterCopy s) := by
    refine ⟨?_, by simp⟩
    intro r member off aligned room
    have one : r = 2#5 := by simpa using member
    subst r
    rw [copied.stack]
    exact rights.stackRead off aligned room
  have restored := Path.one (throughCopy.keeps_placed placed) .wrapper layout.2.2.2.2.2.2.1 copied.cursor
    (sized_phase_grants windows access_checks.2.2.2.2.2.2.1)
  have returnPC : (runDecoded loads (afterCopy s)).pc = s.pc + 108#64 := by
    rw [linear_run_pc loads _ (by decide +kernel), copied.cursor, BitVec.add_assoc]
    rfl
  have finishRun := Path.one (restored.keeps_placed (throughCopy.keeps_placed placed)) .wrapper
    layout.2.2.2.2.2.2.2 returnPC (no_windows access_checks.2.2.2.2.2.2.2)
  unfold complete observation
  rw [show (callerLeave 48).map Op.core = loads ++ finish by decide +kernel, run_append,
    show tailCode = loads ++ finish by decide +kernel, observations_append]
  simpa only [List.append_assoc] using throughCopy.append (restored.append finishRun)

end Crypto.BlsFp2MulNr.RISCV64
