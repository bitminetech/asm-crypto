import Proofs.P256PointLoad.RISCVPublic

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (Op dataEvents checkFragment)
open Crypto.AES128CTR.RISCV64 (observations)

set_option maxRecDepth 19000
set_option maxHeartbeats 8500000

private theorem fixed_arity (op : Op) (s t : CPU) :
    ((op.accesses s).drop 1).length = ((op.accesses t).drop 1).length := by
  cases op with
  | mul | sltu => rfl
  | core ext =>
    cases ext with
    | addImmediateWord => rfl
    | core i =>
      cases i with
      | sub | lui | jal => rfl
      | scalar i => rcases i with ⟨i, _⟩; cases i <;> rfl

private theorem fetch_head (op : Op) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | mul | sltu => rfl
  | core ext =>
    cases ext with
    | addImmediateWord => rfl
    | core i => cases i <;> rfl

theorem observations_public {bytes : List (Array UInt8)} {off : Nat} {ops : List Op} {s t : CPU}
    (checked : checkFragment bytes off ops = true) (pc : s.pc = t.pc)
    (data : dataEvents ops s = dataEvents ops t) :
    observations (ops.map Crypto.AES128CTR.RISCV64.Op.core) s =
      observations (ops.map Crypto.AES128CTR.RISCV64.Op.core) t := by
  rw [observations_core, observations_core]
  induction ops generalizing s t off with
  | nil => rfl
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true] at checked
    have flat : (i.accesses s).drop 1 ++ dataEvents tail (i.step s) =
        (i.accesses t).drop 1 ++ dataEvents tail (i.step t) := data
    obtain ⟨same, after⟩ := List.append_inj flat (fixed_arity i s t)
    have head : i.accesses s = i.accesses t := by
      calc
        _ = .fetch s.pc i.width :: (i.accesses s).drop 1 := fetch_head i s
        _ = .fetch t.pc i.width :: (i.accesses t).drop 1 := by rw [pc, same]
        _ = _ := (fetch_head i t).symm
    cases tail with
    | nil => exact congrArg (· :: []) head
    | cons j rest =>
      have straight : i.linear = true := by simpa using checked.1.2
      have next : (i.step s).pc = (i.step t).pc := by rw [i.linear_pc straight s, i.linear_pc straight t, pc]
      exact congrArg₂ List.cons head (ih checked.2 next after)

end Crypto.P256.PointLoad.RISCV64
