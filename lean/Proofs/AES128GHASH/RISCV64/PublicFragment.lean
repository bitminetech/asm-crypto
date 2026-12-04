import Proofs.AES128GHASH.RISCV64.Fragment
import Proofs.AES128CTR.RISCV64PublicFragment

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)

def publicRequirements : GhashOp → List Reg
  | .aes op => Crypto.AES128CTR.RISCV64.publicRequirements op
  | .mask => []

def publicAfter (op : GhashOp) (known : List Reg) : List Reg :=
  match op with
  | .aes op => Crypto.AES128CTR.RISCV64.publicAfter op known
  | .mask => known.filter (· != 30#5)

theorem public_step {known : List Reg} {s t : CPU} (same : PublicFlow known s t) (op : GhashOp)
    (enough : (publicRequirements op).all known.contains = true) :
    op.accesses s = op.accesses t ∧ PublicFlow (publicAfter op known) (op.step s) (op.step t) := by
  cases op with
  | aes op => exact Crypto.AES128CTR.RISCV64.public_step same op enough
  | mask =>
    refine ⟨congrArg (fun p => [Access.fetch p 4]) same.pc, ?_, ?_⟩
    · simp only [GhashOp.step, execMask, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, same.pc]
    · intro r member
      obtain ⟨knownReg, kept⟩ := List.mem_filter.mp member
      have diff : r ≠ 30#5 := bne_iff_ne.mp kept
      have old := same.regs r knownReg
      by_cases zero : r = 0
      · subst r
        exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · simpa only [GhashOp.step, execMask, Crypto.RISCV64.reg_put, diff, zero, if_false,
          Crypto.RISCV64.reg_advance] using old

def publicPath : List GhashOp → List Reg → Option (List Reg)
  | [], known => some known
  | op :: rest, known =>
    if (publicRequirements op).all known.contains then publicPath rest (publicAfter op known) else none

theorem public_path {ops : List GhashOp} {known out : List Reg} {s t : CPU}
    (checked : publicPath ops known = some out) (same : PublicFlow known s t) :
    observations ops s = observations ops t ∧ PublicFlow out (runGhash ops s) (runGhash ops t) := by
  induction ops generalizing known s t with
  | nil => exact ⟨rfl, Option.some.inj checked ▸ same⟩
  | cons op rest ih =>
    simp only [publicPath] at checked
    split at checked
    · rename_i enough
      obtain ⟨observed, forward⟩ := public_step same op enough
      obtain ⟨remaining, final⟩ := ih checked forward
      exact ⟨congrArg₂ List.cons observed remaining, final⟩
    · contradiction

#print axioms public_path
end AES128GHASH.RV64
