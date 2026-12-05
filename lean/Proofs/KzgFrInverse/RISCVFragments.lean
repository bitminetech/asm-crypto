import Proofs.KzgFrInverse.RISCVLinked
import Proofs.X25519Invert.RISCV64Fragments

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations)

def checkFragment (r : Routine) : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (r.decode off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength r.bytes ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && checkFragment r (off + op.width) tail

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
    LinkedReplay base s (observations ops s) (run ops s) := by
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

theorem LinkedReplay.keeps_exec {r : Routine} {base : Addr} {s t : CPU} {events : List (List Access)}
    (replay : LinkedReplay base s events t) (entry : CodeGrants r.bytes (r.address base) s) :
    CodeGrants r.bytes (r.address base) t := by
  induction replay with
  | nil => exact entry
  | step _ _ _ ih => exact ih (CodeGrants.keep entry _)

theorem LinkedReplay.keeps_permissions {base : Addr} {s t : CPU} {events : List (List Access)}
    (replay : LinkedReplay base s events t) : ∀ p, t.mem.perm p = s.mem.perm p := by
  induction replay with
  | nil => intro _; rfl
  | @step s t r op rest _ _ _ ih => exact fun p => (ih p).trans (op.permissions s p)

theorem LinkedReplay.keeps_access {base : Addr} {s t : CPU} {events : List (List Access)}
    (replay : LinkedReplay base s events t) (access : Access) (allowed : access.permitted s.mem = true) :
    access.permitted t.mem = true := by
  induction replay with
  | nil => exact allowed
  | @step s t r op rest _ _ _ ih =>
    apply ih
    cases op
    · exact Crypto.AES128CTR.RISCV64.Op.permitted_after _ s access allowed
    · exact allowed

end Crypto.Kzg.FrInverse.RISCV64
