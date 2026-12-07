import Proofs.BlsFp2Sqrt.RISCVContext

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

theorem Context.advance_child {base : Addr} {c : Invocation base} {s t : CPU}
    (ctx : Context c s) (permissions : ∀ p, t.mem.perm p = s.mem.perm p)
    (readable : ∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true)
    (preserved : ∀ p, (scope base c.cpu).shared p → t.mem.cells p = s.mem.cells p) :
    Context c t := by
  refine ⟨⟨?_, ?_⟩, fun p => (permissions p).trans (ctx.permissions p), ?_, ?_⟩
  · intro i offset fits
    have room : offset < (codeArea base i).bytes := by
      change offset < Crypto.Keccak256.byteLength (codeBytes i) + 2
      exact Nat.lt.step (Nat.lt.step fits)
    have shared : (scope base c.cpu).shared (codeBase base i + BitVec.ofNat 64 offset) :=
      .inl ⟨i, caller_region_contains_offset (codeArea base i) (c.placed i).window.noWrap offset room⟩
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (preserved _ shared))).trans (ctx.mapped.encoded i offset fits)
  · intro i
    simpa only [Arm64.Memory.canExec, allPerm_eq_of_perm permissions (·.x)] using ctx.mapped.executable i
  · intro a h
    have permitted := ctx.permitted a h
    cases a with
    | fetch address bytes =>
      simpa only [Access.permitted, Arm64.Memory.canExec, allPerm_eq_of_perm permissions (·.x)] using permitted
    | read address width =>
      simp only [Access.permitted, Bool.and_eq_true] at permitted ⊢
      exact ⟨permitted.1, readable _ _ permitted.2⟩
    | write address width =>
      simpa only [Access.permitted, Arm64.Memory.canWrite, allPerm_eq_of_perm permissions (fun p => p.w && !p.x)]
        using permitted
  · intro p literal
    exact (preserved p (.inr (.inl literal))).trans (ctx.constants p literal)

end Crypto.BlsFp2Sqrt.RISCV64
