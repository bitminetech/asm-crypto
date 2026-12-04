import Proofs.AES128GHASH.RISCV64.NativeStep

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt)
open LeanRV64D (instruction)

inductive NativeRegisterPath : Machine → CPU → List GhashOp → List (List Access) → Machine → CPU → Prop where
  | nil (m : Machine) (s : CPU) : NativeRegisterPath m s [] [] m s
  | cons {m next final : Machine} {s out : CPU} {op : GhashOp} {ops : List GhashOp}
      {events : List (List Access)} {ast : instruction}
      (projection : projectGhash (op.width, ast) = some op)
      (retired : stepScalar.run m = .ok (some ast) next)
      (later : NativeRegisterPath next (op.step s) ops events final out) :
      NativeRegisterPath m s (op :: ops) (op.accesses s :: events) final out

private def widths (ops : List GhashOp) : Nat := (ops.map GhashOp.width).sum

theorem sail_register_path {base : Addr} {s : CPU} {m : Machine} {off : Nat} {ops : List GhashOp}
    (check : checkRegisterPath off ops = true) (inside : 0x208 ≤ off) (fit : off + widths ops ≤ 0x24c)
    (ordinary : ops.all GhashOp.ordinary = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (code : loaded base s)
    (grants : CodeGrants imageBytes base s) (place : ChunkCodePlacement imageBytes base s.mem)
    (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, NativeRegisterPath m s ops (observations ops s) final (runGhash ops s) ∧
      StateAgrees final (runGhash ops s) ∧ SystemRegistersAgree m final := by
  induction ops generalizing s off m with
  | nil => exact ⟨m, .nil m s, view, fun _ _ => rfl⟩
  | cons op later ih =>
    simp only [checkRegisterPath, Bool.and_eq_true, decide_eq_true_eq] at check
    simp only [List.all_cons, Bool.and_eq_true] at ordinary
    obtain ⟨⟨⟨⟨parsed, even, imageFit, bound, positive⟩, registers⟩, linear⟩, rest⟩ := check
    have widthEq : widths (op :: later) = op.width + widths later := rfl
    have upper : off < 0x24c := by rw [widthEq] at fit; omega
    obtain ⟨access, mem⟩ := op.register_effect registers s
    have accessGrants : (op.accesses s).all (Access.permitted s.mem) = true := by
      rw [access]
      simpa using executableAt grants off op.width pc even imageFit
    obtain ⟨ast, next, projected, retired, nextView, system⟩ :=
      cycle_step_in_sail board view code place ⟨inside, upper⟩ pc parsed registers ordinary.1 accessGrants
    cases later with
    | nil => exact ⟨next, .cons projected retired (.nil _ _), nextView, system⟩
    | cons second remaining =>
      have moved := op.linear_pc (by simpa using linear) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      have keepsCode : loaded base (op.step s) := by unfold loaded; rw [mem]; exact code
      have keepsGrants : CodeGrants imageBytes base (op.step s) :=
        ⟨grants.align, by rw [mem]; exact grants.executable⟩
      have keepsPlace : ChunkCodePlacement imageBytes base (op.step s).mem := by rw [mem]; exact place
      have remainingFit : off + op.width + widths (second :: remaining) ≤ 0x24c := by
        rw [widthEq] at fit
        omega
      obtain ⟨final, run, agreement, stable⟩ := ih rest (by omega) remainingFit ordinary.2
        moved keepsCode keepsGrants keepsPlace (board.of_system system) nextView
      exact ⟨final, .cons projected retired run, agreement, system.trans stable⟩

theorem sail_cycle {base : Addr} {s : CPU} {m : Machine}
    (pc : s.pc = base + 0x208#64) (code : loaded base s)
    (grants : CodeGrants imageBytes base s) (place : ChunkCodePlacement imageBytes base s.mem)
    (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, NativeRegisterPath m s cycleCode (observations cycleCode s) final (cycle s) ∧
      StateAgrees final (cycle s) ∧ SystemRegistersAgree m final := by
  rw [← run_cycle_code]
  exact sail_register_path check_cycle (by decide) (by decide +kernel) cycle_ordinary
    pc code grants place board view

#print axioms sail_cycle
end AES128GHASH.RV64
