import Proofs.BlsG2Mul.ARMSelectRound

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

namespace Crypto.BlsG2Mul.ARM64
open Arm64

def selectSteps (s : State) : Nat → State
  | 0 => s
  | n + 1 => selectRound (selectSteps s n)

structure LoopView (s out : State) (n : Nat) : Prop where
  cursor : out.readReg64 .x13 = offset n
  bitreg : out.readReg64 .x10 = s.readReg64 .x10
  point : out.readReg64 .x20 = s.readReg64 .x20
  output : out.readReg64 .x19 = s.readReg64 .x19
  index : out.readReg64 .x21 = s.readReg64 .x21
  scalar : out.readReg64 .x22 = s.readReg64 .x22
  scratch : out.readReg64 .x14 = s.readReg64 .x14
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc + (if n = 36 then 32#64 else 0#64)

theorem selectSteps_view (s : State) (bit : Bool)
    (hbit : s.readReg64 .x10 = if bit then 1#64 else 0#64)
    (hc : s.readReg64 .x13 = offset 0)
    : ∀ n, n ≤ 36 → (∀ j, j < n →
      (selectSteps s j).mem.canRead (dst (selectSteps s j)) 8 = true ∧
      (selectSteps s j).mem.canRead (src (selectSteps s j)) 8 = true ∧
      (selectSteps s j).mem.canWrite (dst (selectSteps s j)) 8 = true) → LoopView s (selectSteps s n) n := by
  intro n hn
  induction n with
  | zero =>
    intro hperm
    constructor <;> simp [selectSteps, hc]
  | succ n ih =>
    intro hperm
    have hn18 : n < 36 := by omega
    have prev := ih (by omega) (fun j hj => hperm j (by omega))
    have perms := hperm n (by omega)
    have step := selectRound_effect (selectSteps s n) bit ⟨n, hn18⟩
      (prev.bitreg.trans hbit) prev.cursor perms.1 perms.2.1 perms.2.2
    change LoopView s (selectRound (selectSteps s n)) (n + 1)
    constructor
    · exact step.cursor
    · exact step.bitreg.trans prev.bitreg
    · exact step.point.trans prev.point
    · exact step.output.trans prev.output
    · exact step.index.trans prev.index
    · exact step.scalar.trans prev.scalar
    · exact step.scratch.trans prev.scratch
    · exact step.stack.trans prev.stack
    · exact step.status.trans prev.status
    · rw [step.pc, prev.pc]
      have ne : n ≠ 36 := by omega
      simp only [ne, ↓reduceIte, BitVec.add_zero]
      by_cases last : n + 1 = 36 <;> simp [last]

def selectedMemory (m : Memory) (base point : BitVec 64) (bit : Bool) : Nat → Memory
  | 0 => m
  | n + 1 =>
    let m := selectedMemory m base point bit n
    m.write64 (base + offset n) (m.read64 (if bit then point + offset n else base + offset n))

theorem selectSteps_memory (s : State) (bit : Bool)
    (hbit : s.readReg64 .x10 = if bit then 1#64 else 0#64)
    (hc : s.readReg64 .x13 = offset 0)
    : ∀ n, n ≤ 36 → (∀ j, j < n →
      (selectSteps s j).mem.canRead (dst (selectSteps s j)) 8 = true ∧
      (selectSteps s j).mem.canRead (src (selectSteps s j)) 8 = true ∧
      (selectSteps s j).mem.canWrite (dst (selectSteps s j)) 8 = true) → (selectSteps s n).mem =
      selectedMemory s.mem (s.readReg64 .x14) (s.readReg64 .x20) bit n := by
  intro n hn
  induction n with
  | zero => intro hperm; rfl
  | succ n ih =>
    intro hperm
    have hn18 : n < 36 := by omega
    have prior (j : Nat) (hj : j < n) := hperm j (by omega)
    have prev := selectSteps_view s bit hbit hc n (by omega) prior
    have perms := hperm n (by omega)
    have step := selectRound_effect (selectSteps s n) bit ⟨n, hn18⟩
      (prev.bitreg.trans hbit) prev.cursor perms.1 perms.2.1 perms.2.2
    change (selectRound (selectSteps s n)).mem = _
    rw [step.mem]
    simp only [dst, src, prev.scratch, prev.point, prev.cursor, ih (by omega) prior, selectedMemory]

theorem selectedMemory_readable (m : Memory) (base point : BitVec 64) (bit : Bool)
    (n : Nat) (addr : BitVec 64) (width : Nat) (h : m.canRead addr width = true) :
    (selectedMemory m base point bit n).canRead addr width = true := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ ih

theorem selectedMemory_writable (m : Memory) (base point : BitVec 64) (bit : Bool)
    (n : Nat) (addr : BitVec 64) (width : Nat) :
    (selectedMemory m base point bit n).canWrite addr width = m.canWrite addr width := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [selectedMemory, Crypto.ARM64.Imported.canWrite_write64, ih]

theorem selectSteps_access (s : State) (bit : Bool)
    (hbit : s.readReg64 .x10 = if bit then 1#64 else 0#64)
    (hc : s.readReg64 .x13 = offset 0)
    (access : ∀ j, j < 36 →
      s.mem.canRead (s.readReg64 .x14 + offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20 + offset j) 8 = true ∧
      s.mem.canWrite (s.readReg64 .x14 + offset j) 8 = true) :
    ∀ j, j < 36 →
      (selectSteps s j).mem.canRead (dst (selectSteps s j)) 8 = true ∧
      (selectSteps s j).mem.canRead (src (selectSteps s j)) 8 = true ∧
      (selectSteps s j).mem.canWrite (dst (selectSteps s j)) 8 = true := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have prior (i : Nat) (hi : i < j) := ih i hi (by omega)
    have view := selectSteps_view s bit hbit hc j (by omega) prior
    have mem := selectSteps_memory s bit hbit hc j (by omega) prior
    have a := access j hj
    simp only [dst, src, view.scratch, view.point, view.cursor, mem]
    exact ⟨selectedMemory_readable _ _ _ _ _ _ _ a.1,
      selectedMemory_readable _ _ _ _ _ _ _ a.2.1,
      (selectedMemory_writable _ _ _ _ _ _ _).trans a.2.2⟩

#print axioms selectSteps_access
#print axioms selectSteps_memory
#print axioms selectSteps_view
end Crypto.BlsG2Mul.ARM64
