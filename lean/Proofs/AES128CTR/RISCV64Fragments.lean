import Proofs.AES128CTR.RISCV64Linked
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt)

theorem run_core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    runDecoded (ops.map Op.core) s = Crypto.Poly1305.RISCV64.execute ops s := by
  simp only [runDecoded, Crypto.Poly1305.RISCV64.execute, List.foldl_map, Op.step]

def Op.linear : Op → Bool
  | .core op => op.linear
  | .branchNonnegative .. => false
  | _ => true

theorem Op.linear_pc (op : Op) (linear : op.linear = true) (s : CPU) :
    (op.step s).pc = s.pc + BitVec.ofNat 64 op.width := by
  cases op with
  | core op => exact op.linear_pc linear s
  | branchNonnegative => cases linear
  | loadUnsignedWord | setIfZero | xorImmediate => rfl

theorem linear_run_pc (ops : List Op) (s : CPU) (linear : ops.all Op.linear = true) :
    (runDecoded ops s).pc = s.pc + BitVec.ofNat 64 (ops.map Op.width).sum := by
  induction ops generalizing s with
  | nil => simp [runDecoded]
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at linear
    change (runDecoded tail (op.step s)).pc = s.pc + BitVec.ofNat 64 (op.width + (tail.map Op.width).sum)
    rw [ih _ linear.2, op.linear_pc linear.1, BitVec.ofNat_add, BitVec.add_assoc]

theorem Op.keeps_read (op : Op) (s : CPU) (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) :
    (op.step s).mem.canRead p n = true := by
  cases op with
  | core op => exact (op.memory_grants s p n).2 allowed
  | loadUnsignedWord | setIfZero | xorImmediate => exact allowed
  | branchNonnegative => simp only [Op.step]; split <;> exact allowed

theorem Op.permitted_after (op : Op) (s : CPU) (a : Access) (allowed : a.permitted s.mem = true) :
    a.permitted (op.step s).mem = true := by
  cases a with
  | fetch p n =>
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) p n
    simpa only [Access.permitted, Arm64.Memory.canExec, same] using allowed
  | write p w =>
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (fun p => p.w && !p.x) p w.bytes
    simpa only [Access.permitted, Arm64.Memory.canWrite, same] using allowed
  | read p w =>
    simp only [Access.permitted, Bool.and_eq_true] at allowed ⊢
    exact ⟨allowed.1, op.keeps_read s p w.bytes allowed.2⟩

private theorem fetch_head (op : Op) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op => cases op <;> rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl

def checkFragment (r : CtrRoutine) : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (r.decode off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength r.bytes ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && checkFragment r (off + op.width) tail

def DataGrants : List Op → CPU → Prop
  | [], _ => True
  | op :: tail, s =>
    ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧ DataGrants tail (op.step s)

theorem data_grants_append (one other : List Op) (s : CPU) :
    DataGrants (one ++ other) s ↔ DataGrants one s ∧ DataGrants other (runDecoded one s) := by
  induction one generalizing s with
  | nil => simp [DataGrants, runDecoded]
  | cons op tail ih =>
    simp only [List.cons_append, DataGrants, ih, runDecoded, List.foldl_cons, and_assoc]

abbrev CodeExecutable (base : Addr) (s : CPU) : Prop :=
  ∀ r : CtrRoutine, CodeGrants r.bytes (r.address base) s

theorem CodeExecutable.after_step {base : Addr} {s : CPU} (entry : CodeExecutable base s) (op : Op) :
    CodeExecutable base (op.step s) := by
  intro r
  have permissions := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x)
    (r.address base) (byteLength r.bytes)
  exact ⟨(entry r).align, by simpa only [Arm64.Memory.canExec, permissions] using (entry r).executable⟩

theorem CtrNativeRun.keeps_exec {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events t) (entry : CodeExecutable base s) : CodeExecutable base t := by
  induction run with
  | nil => exact entry
  | step _ _ _ ih => exact ih (entry.after_step _)

theorem CtrNativeRun.keeps_read {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events t) (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction run with
  | nil => exact allowed
  | @step s t r op events _ _ _ ih => exact ih (op.keeps_read s p n allowed)

theorem CtrNativeRun.permitted_after {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events t) (a : Access) (allowed : a.permitted s.mem = true) :
    a.permitted t.mem = true := by
  induction run with
  | nil => exact allowed
  | @step s t r op events _ _ _ ih => exact ih (op.permitted_after s a allowed)

def observations : List Op → CPU → List (List Access)
  | [], _ => []
  | op :: rest, s => op.accesses s :: observations rest (op.step s)

theorem observations_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.length_cons, ih]

theorem observations_append (front back : List Op) (s : CPU) :
    observations (front ++ back) s = observations front s ++ observations back (runDecoded front s) := by
  induction front generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [List.cons_append, observations, ih, runDecoded, List.foldl_cons]

theorem fragment_observed {r : CtrRoutine} {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment r off ops = true)
    (pc : s.pc = r.address base + BitVec.ofNat 64 off) (code : CtrCodeLoaded base s.mem)
    (entry : CodeExecutable base s) (data : DataGrants ops s) :
    CtrNativeRun base s (observations ops s) (runDecoded ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil s
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨decoded, even, range, bound⟩, linear⟩, rest⟩ := checked
    have fetch := executableAt (entry r) off op.width pc even range
    have grants : (op.accesses s).all (Access.permitted s.mem) = true := by
      conv_lhs => rw [fetch_head op s]
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨fetch, data.1⟩
    have first := r.fetch_loaded code pc bound decoded
    cases tail with
    | nil => exact .step first grants (.nil _)
    | cons next back =>
      have moved := op.linear_pc (by simpa using linear) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      exact .step first grants (ih rest moved (code.after_step grants) (entry.after_step op) data.2)

theorem fragment_replay {r : CtrRoutine} {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment r off ops = true)
    (pc : s.pc = r.address base + BitVec.ofNat 64 off) (code : CtrCodeLoaded base s.mem)
    (entry : CodeExecutable base s) (data : DataGrants ops s) :
    ∃ events, CtrNativeRun base s events (runDecoded ops s) ∧ events.length = ops.length :=
  ⟨observations ops s, fragment_observed checked pc code entry data, observations_length ops s⟩

end Crypto.AES128CTR.RISCV64
