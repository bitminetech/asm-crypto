import Proofs.P256ModMul.ARMEqual

namespace Crypto.Ed25519.ScalarMul.ARM64

open Crypto.ARM64.Imported
open Crypto.P256.ModMul (referenceBytes)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.Kzg.FrMul.ARM64 (clear)
open EthLib.Base.ByteOrder (toLE)

def old : List Arm64.Instr := Crypto.P256.ModMul.ARM64.code

def move (dst src : Arm64.Reg) : Arm64.Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def reorder : List Arm64.Instr := [move .x4 .x0, move .x0 .x3, move .x3 .x2, move .x2 .x1, move .x1 .x4]

def core := old.dropLast

def returnOk : List Arm64.Instr := [clear .x0, .ret .lr]

def code := reorder ++ core ++ returnOk

def reordered (s : Arm64.State) := runDecoded reorder s

def execute (s : Arm64.State) := runDecoded code s

private theorem run_append (before after : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (before ++ after) s = runDecoded after (runDecoded before s) := by
  induction before generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, runDecoded, ih]

set_option maxRecDepth 32768 in
private theorem split_old : old = core ++ [.ret .lr] := by decide +kernel

private theorem return_eq (s : Arm64.State) :
    runDecoded returnOk s = (runDecoded [.ret .lr] s).writeReg64 .x0 0 := by
  rfl

theorem reorder_effect (s : Arm64.State) :
    (reordered s).readReg64 .x0 = s.readReg64 .x3 ∧
    (reordered s).readReg64 .x1 = s.readReg64 .x0 ∧
    (reordered s).readReg64 .x2 = s.readReg64 .x1 ∧
    (reordered s).readReg64 .x3 = s.readReg64 .x2 ∧
    (reordered s).mem = s.mem ∧ (reordered s).readReg64 .lr = s.readReg64 .lr ∧
    (reordered s).status = s.status := by
  simp [reordered, reorder, move, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
private theorem execute_eq (s : Arm64.State) : execute s = (runDecoded old (reordered s)).writeReg64 .x0 0 := by
  unfold execute code
  rw [List.append_assoc, run_append, ← reordered, run_append, return_eq, ← run_append, ← split_old]

def effect (s out : Arm64.State) : Prop :=
  ∃ output : Words, out.mem = writeLimbs s.mem (s.readReg64 .x3) output ∧
    toLE 32 output.value = referenceBytes (toLE 32 (readLimbs s.mem (s.readReg64 .x2)).value)
      (toLE 32 (readLimbs s.mem (s.readReg64 .x0)).value)
      (toLE 32 (readLimbs s.mem (s.readReg64 .x1)).value) ∧
    out.pc = s.readReg64 .lr ∧ out.status = s.status ∧ out.readReg64 .x0 = 0

private theorem effect_transfer (s norm out : Arm64.State)
    (memory : norm.mem = s.mem) (dest : norm.readReg64 .x0 = s.readReg64 .x3)
    (lhs : norm.readReg64 .x1 = s.readReg64 .x0) (rhs : norm.readReg64 .x2 = s.readReg64 .x1)
    (modulus : norm.readReg64 .x3 = s.readReg64 .x2)
    (ra : norm.readReg64 .lr = s.readReg64 .lr) (live : norm.status = s.status)
    (output : Words) (written : out.mem = writeLimbs norm.mem (norm.readReg64 .x0) output)
    (value : toLE 32 output.value = referenceBytes (toLE 32 (readLimbs norm.mem (norm.readReg64 .x3)).value)
      (toLE 32 (readLimbs norm.mem (norm.readReg64 .x1)).value)
      (toLE 32 (readLimbs norm.mem (norm.readReg64 .x2)).value))
    (ret : out.pc = norm.readReg64 .lr) (status : out.status = norm.status) :
    effect s (out.writeReg64 .x0 0) := by
  refine ⟨output, ?_, ?_, ret.trans ra, status.trans live, rfl⟩
  · change out.mem = _
    rw [written, memory, dest]
  · simpa only [memory, lhs, rhs, modulus] using value

attribute [local irreducible] execute reordered

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem serial (s : Arm64.State) (can : Crypto.P256.ModMul.ARM64.Operands (reordered s)) :
    effect s (execute s) := by
  obtain ⟨dest, lhs, rhs, modulus, memory, ra, live⟩ := reorder_effect s
  obtain ⟨output, written, value, ret, status⟩ := Crypto.P256.ModMul.ARM64.serial_effect _ can
  rw [execute_eq]
  exact effect_transfer _ _ _ memory dest lhs rhs modulus ra live output written value ret status

end Crypto.Ed25519.ScalarMul.ARM64
