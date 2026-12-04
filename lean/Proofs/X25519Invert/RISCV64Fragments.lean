import Proofs.X25519Invert.RISCV64Linked
import Proofs.X25519Invert.RISCV64ExponentTable

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)

def Op.linear : Op → Bool
  | .core (.core op) => op.linear
  | .core (.branchNonnegative ..) => false
  | _ => true

theorem Op.linear_pc (op : Op) (linear : op.linear = true) (s : CPU) :
    (op.step s).pc = s.pc + BitVec.ofNat 64 op.width := by
  cases op with
  | shiftRight => rfl
  | core inner =>
    cases inner with
    | core poly => exact poly.linear_pc linear s
    | branchNonnegative => contradiction
    | loadUnsignedWord | setIfZero | xorImmediate => rfl

def observations : List Op → CPU → List (List Access)
  | [], _ => []
  | op :: rest, s => op.accesses s :: observations rest (op.step s)

def checkFragment (r : Routine) : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (r.decode off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength r.bytes ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && checkFragment r (off + op.width) tail

def DataGrants : List Op → CPU → Prop
  | [], _ => True
  | op :: rest, s =>
    ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧ DataGrants rest (op.step s)

theorem dataGrants_append (one other : List Op) (s : CPU) :
    DataGrants (one ++ other) s ↔ DataGrants one s ∧ DataGrants other (execute one s) := by
  induction one generalizing s with
  | nil => simp [DataGrants, execute]
  | cons op tail ih =>
    simp only [List.cons_append, DataGrants, ih, execute, List.foldl_cons, and_assoc]

private theorem fetch_head (op : Op) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | shiftRight => rfl
  | core inner =>
    cases inner with
    | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl
    | core poly =>
      cases poly with
      | mul | sltu => rfl
      | core ext =>
        cases ext with
        | addImmediateWord => rfl
        | core instr => cases instr <;> rfl

private theorem CodeGrants.keep {r : Routine} {base : Addr} {s : CPU} (entry : CodeGrants r.bytes base s) (op : Op) :
    CodeGrants r.bytes base (op.step s) := by
  have permissions := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) base (byteLength r.bytes)
  exact ⟨entry.align, by simpa only [Arm64.Memory.canExec, permissions] using entry.executable⟩

private theorem executableAt {r : Routine} {base : Addr} {s : CPU}
    (entry : CodeGrants r.bytes base s) (off width : Nat) (pc : s.pc = base + BitVec.ofNat 64 off)
    (even : off % 2 = 0) (fit : off + width ≤ byteLength r.bytes) :
    (Access.fetch s.pc width).permitted s.mem = true := by
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  · have aligned := entry.align
    rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp entry.executable _ (by omega)

theorem fragment_replay {r : Routine} {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment r off ops = true)
    (pc : s.pc = r.address base + BitVec.ofNat 64 off) (code : LinkedCodeLoaded base s.mem)
    (entry : CodeGrants r.bytes (r.address base) s) (data : DataGrants ops s) :
    LinkedReplay base s (observations ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil s
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨parsed, even, fits, bound⟩, linear⟩, rest⟩ := checked
    have read := executableAt entry off op.width pc even fits
    have grants : (op.accesses s).all (Access.permitted s.mem) = true := by
      conv_lhs => rw [fetch_head op s]
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨read, data.1⟩
    have first := Routine.fetch_loaded code pc bound parsed
    cases tail with
    | nil => exact .step first grants (.nil _)
    | cons next back =>
      have moved := op.linear_pc (by simpa using linear) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      have after := ih rest moved (code.after_step grants) (CodeGrants.keep entry op) data.2
      exact .step first grants after

end Crypto.X25519.Invert.RISCV64
