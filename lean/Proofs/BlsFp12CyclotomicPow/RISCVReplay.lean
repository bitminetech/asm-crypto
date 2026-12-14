import Proofs.BlsFp12CyclotomicPow.RISCVEntry

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)

theorem Placed.loaded {start s : CPU} (code : Placed start s) : LinkedCodeLoaded start.pc s.mem := by
  refine ⟨code.image .wrapper, ?_⟩
  intro j fits
  have inside : j < byteLength riscvInstructions + 2 := by omega
  have granted := (allPerm_true_iff _ _ _ _).mp (code.execute .wrapper) j inside
  change (s.mem.perm (start.pc + BitVec.ofNat 64 j)).x = true at granted
  simp [granted]

theorem Placed.step {start s : CPU} (code : Placed start s) (op : Op)
    (grants : (op.accesses s).all (Access.permitted s.mem) = true) : Placed start (op.step s) := by
  refine ⟨?_, ?_, ?_, code.even⟩
  · intro i j fits
    let p := i.address start + BitVec.ofNat 64 j
    have granted := (allPerm_true_iff _ _ _ _).mp (code.execute i) j (by omega)
    change (s.mem.perm p).x = true at granted
    have same := op.protected_cell s p grants (by simp [granted])
    change UInt8.ofBitVec ((op.step s).mem.read8 p) = _
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ same)).trans (code.image i j fits)
  · intro i
    simp only [Arm64.Memory.canExec, allPerm_eq_of_perm (op.permissions s) (·.x)]
    exact code.execute i
  · intro rotate j fits
    let i := BlsFp12MulStandard.RISCV64.fetchImage rotate
    have bound : j < 2 := by cases rotate <;> exact fits
    let p := (Image.multiply i).address start + BitVec.ofNat 64 (byteLength i.bytes + j)
    have executable : (s.mem.perm p).x = true :=
      (allPerm_true_iff _ _ _ _).mp (code.execute (.multiply i)) (byteLength i.bytes + j)
        (by change _ < byteLength i.bytes + 2; omega)
    have keep := op.protected_cell s p grants (by simp [executable])
    exact (Crypto.ARM64.Imported.read8_of_cell _ keep).trans (code.suffix rotate j fits)

theorem LinkedReplay.keeps_placement {start s out : CPU} {events : List (List Access)}
    (run : LinkedReplay start.pc s events out) (code : Placed start s) :
    Placed start out := by
  induction run with
  | nil => exact code
  | step _ grants _ ih => exact ih (code.step _ grants)

inductive Ready (start : CPU) : CPU → List Op → Prop where
  | nil (s : CPU) : Ready start s []
  | cons {s : CPU} {op : Op} {tail : List Op} (off : Nat)
      (pc : s.pc = start.pc + BitVec.ofNat 64 off) (fits : off < 2^64)
      (decode : decodeAt off = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (rest : Ready start (op.step s) tail) : Ready start s (op :: tail)

def observations : List Op → CPU → List (List Access)
  | [], _ => []
  | op :: rest, s => op.accesses s :: observations rest (op.step s)

theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, observations, execute, List.foldl_cons, ih]

@[simp] theorem observations_length (ops : List Op) (s : CPU) :
    (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => simp [observations, ih]

theorem replay_observations {start s : CPU} {ops : List Op}
    (ready : Ready start s ops) (placed : Placed start s) :
    LinkedReplay start.pc s (observations ops s) (execute ops s) := by
  induction ready with
  | nil => exact .nil _
  | cons off pc fits atSite grants _ ih =>
    exact .step (fetch_loaded placed.loaded pc fits atSite) grants (ih (placed.step _ grants))

theorem replay {start s : CPU} {ops : List Op} (ready : Ready start s ops) (placed : Placed start s) :
    ∃ events, LinkedReplay start.pc s events (execute ops s) ∧ events.length = ops.length := by
  exact ⟨_, replay_observations ready placed, observations_length _ _⟩

theorem replay_path {start s : CPU} {ops : List Op} (ready : Ready start s ops) (placed : Placed start s) :
    ∃ events, Path start s events (execute ops s) ∧ events.length = ops.length := by
  obtain ⟨events, run, length⟩ := replay ready placed
  exact ⟨events, by simpa using Path.wrapper placed.loaded (placed.execute .wrapper) run (.nil _), length⟩

theorem step_at {start s : CPU} (placed : Placed start s) (off : Nat) (op : Op)
    (pc : s.pc = start.pc + BitVec.ofNat 64 off) (fits : off < 2^64) (decoded : decodeAt off = some op)
    (grants : (op.accesses s).all (Access.permitted s.mem) = true) :
    LinkedReplay start.pc s [op.accesses s] (op.step s) :=
  .step (fetch_loaded placed.loaded pc fits decoded) grants (.nil _)

theorem Placed.fetch_permitted {start s : CPU} (placed : Placed start s) (off width : Nat)
    (pc : s.pc = start.pc + BitVec.ofNat 64 off) (fits : off + width ≤ byteLength riscvInstructions + 2)
    (evenOff : off % 2 = 0) : (Access.fetch s.pc width).permitted s.mem = true := by
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    simp [evenOff, show start.pc.toNat % 2 = 0 from placed.even .wrapper]
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨even, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro j bound
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have inside : off + j < byteLength riscvInstructions + 2 := by omega
  exact (allPerm_true_iff _ _ _ _).mp (placed.execute .wrapper) (off+j) inside

def Op.linear : Op → Bool
  | .core op => op.linear
  | .shiftRight .. => true
  | .branchNonnegative .. | .branchNegative .. => false

theorem Op.linear_pc (op : Op) (s : CPU) (h : op.linear = true) :
    (op.step s).pc = s.pc + BitVec.ofNat 64 op.width := by
  cases op with
  | core poly => exact poly.linear_pc h s
  | shiftRight => rfl
  | branchNonnegative | branchNegative => cases h

def checkFragment : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (decodeAt off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength riscvInstructions ∧ off < 2^64) &&
      (tail.isEmpty || op.linear) && checkFragment (off + op.width) tail

def DataGrants : List Op → CPU → Prop
  | [], _ => True
  | op :: rest, s =>
    ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧ DataGrants rest (op.step s)

theorem data_append (a b : List Op) (s : CPU) :
    DataGrants (a ++ b) s ↔ DataGrants a s ∧ DataGrants b (execute a s) := by
  induction a generalizing s with
  | nil => simp [DataGrants, execute]
  | cons op rest ih =>
    simp only [List.cons_append, DataGrants, ih, execute, List.foldl_cons, and_assoc]

theorem fetch_head (op : Op) (s : CPU) :
    op.accesses s = Access.fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | shiftRight | branchNegative | branchNonnegative => rfl
  | core poly =>
    cases poly with
    | mul | sltu => rfl
    | core chacha =>
      cases chacha with
      | addImmediateWord => rfl
      | core hmac => cases hmac <;> rfl

theorem fragment_ready {start s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment off ops = true) (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (placed : Placed start s) (data : DataGrants ops s) : Ready start s ops := by
  induction ops generalizing off s with
  | nil => exact .nil _
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨code, even, inside, fits⟩, linear⟩, after⟩ := checked
    have head : (Access.fetch s.pc op.width).permitted s.mem = true :=
      placed.fetch_permitted off op.width pc (by omega) even
    have grants : (op.accesses s).all (Access.permitted s.mem) = true := by
      rw [fetch_head op s]
      exact Bool.and_eq_true_iff.mpr ⟨head, data.1⟩
    refine .cons off pc fits code grants ?_
    cases tail with
    | nil => exact .nil _
    | cons j rest =>
      have moved := op.linear_pc s (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      exact ih after moved (placed.step _ grants) data.2

theorem fragment_run {start s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment off ops = true) (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (placed : Placed start s) (data : DataGrants ops s) :
    ∃ events, Path start s events (execute ops s) ∧ events.length = ops.length :=
  replay_path (fragment_ready checked pc placed data) placed

theorem fragment_observations {start s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment off ops = true) (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (placed : Placed start s) (data : DataGrants ops s) :
    Path start s (observations ops s) (execute ops s) := by
  simpa using Path.wrapper placed.loaded (placed.execute .wrapper)
    (replay_observations (fragment_ready checked pc placed data) placed) (.nil _)

end Crypto.BlsFp12CyclotomicPow.RISCV64
