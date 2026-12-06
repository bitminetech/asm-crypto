import Proofs.Ed25519PublicKey.RISCV64PointMulLoop
import Proofs.Ed25519PublicKey.RISCV64PointCorePublicTrace
import Proofs.Ed25519PublicKey.RISCV64PointMulCallArgs

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute publicPath public_path PublicFlow)

private theorem publicArguments (code : List Op) (checked : (publicPath code []).isSome = true)
    {s t : CPU} (pc : s.pc = t.pc) : observePolyCode code s = observePolyCode code t := by
  obtain ⟨_, known⟩ := Option.isSome_iff_exists.mp checked
  have initial : PublicFlow [] s t := ⟨pc, by simp⟩
  have same := (public_path known initial).1
  exact (observePoly_eq code s).trans (same.trans (observePoly_eq code t).symm)

theorem doubleCall_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (first : PointMulIterationPlacement s) (second : PointMulIterationPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    ∃ es, BorrowedSailTrace a.protected s es (doubleEntry s) ∧ BorrowedSailTrace b.protected t es (doubleEntry t) ∧
      PublicFlow (coreEntryPublicRegisters .doubling) (doubleEntry s) (doubleEntry t) ∧ es.length = pointDoubleCall.length := by
  have trace := publicArguments pointDoubleCall (by decide +kernel) pc
  have ranS := borrowedSegment_observed first.doubleCall (by decide +kernel) (by decide +kernel) double_decode rs
  have ranT := borrowedSegment_observed second.doubleCall (by decide +kernel) (by decide +kernel) double_decode rt
  have x := doubleEntry_args s
  have y := doubleEntry_args t
  refine ⟨_, ranS, trace.symm ▸ ranT, ⟨x.pc.trans ((congrArg (· + 724#64) pc).trans y.pc.symm), ?_⟩, observePolyCode_length _ _⟩
  intro r h
  simp only [coreEntryPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
  · exact x.link.trans ((congrArg (· + 8#64) pc).trans y.link.symm)
  · exact x.stack.trans (sp.trans y.stack.symm)
  · exact x.target.trans (sp.trans y.target.symm)
  · exact x.input.trans (sp.trans y.input.symm)

theorem addCall_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (first : PointMulIterationPlacement s) (second : PointMulIterationPlacement t)
    (rs : ScopedPermissions a (mulDoubled s).mem) (rt : ScopedPermissions b (mulDoubled t).mem)
    (pc : (mulDoubled s).pc = (mulDoubled t).pc) (sp : (mulDoubled s).reg 2#5 = (mulDoubled t).reg 2#5) :
    ∃ es, BorrowedSailTrace a.protected (mulDoubled s) es (addEntry (mulDoubled s)) ∧
      BorrowedSailTrace b.protected (mulDoubled t) es (addEntry (mulDoubled t)) ∧
      PublicFlow (coreEntryPublicRegisters .addition) (addEntry (mulDoubled s)) (addEntry (mulDoubled t)) ∧ es.length = pointAddCall.length := by
  have trace := publicArguments pointAddCall (by decide +kernel) pc
  have ranS := borrowedSegment_observed first.addCall (by decide +kernel) (by decide +kernel) addition_decode rs
  have ranT := borrowedSegment_observed second.addCall (by decide +kernel) (by decide +kernel) addition_decode rt
  have x := addEntry_args (mulDoubled s)
  have y := addEntry_args (mulDoubled t)
  refine ⟨_, ranS, trace.symm ▸ ranT, ⟨x.pc.trans ((congrArg (· + 204#64) pc).trans y.pc.symm), ?_⟩, observePolyCode_length _ _⟩
  intro r h
  simp only [coreEntryPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
  · exact x.link.trans ((congrArg (· + 10#64) pc).trans y.link.symm)
  · exact x.stack.trans (sp.trans y.stack.symm)
  · exact x.target.trans ((congrArg (· + 128#64) sp).trans y.target.symm)
  · exact x.left.trans (sp.trans y.left.symm)
  · exact x.right.trans ((congrArg (· + 256#64) sp).trans y.right.symm)

set_option maxRecDepth 8192 in
theorem doubleCall_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (first : PointMulIterationPlacement s) (second : PointMulIterationPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    ∃ es, BorrowedSailTrace a.protected s es (doubleEntry s) ∧ BorrowedSailTrace b.protected t es (doubleEntry t) ∧
      PublicFlow (coreEntryPublicRegisters .doubling) (doubleEntry s) (doubleEntry t) := by
  obtain ⟨es, a', b', agree, _⟩ := doubleCall_sailTracePublic_count first second rs rt pc sp
  exact ⟨es, a', b', agree⟩

set_option maxRecDepth 8192 in
theorem addCall_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (first : PointMulIterationPlacement s) (second : PointMulIterationPlacement t)
    (rs : ScopedPermissions a (mulDoubled s).mem) (rt : ScopedPermissions b (mulDoubled t).mem)
    (pc : (mulDoubled s).pc = (mulDoubled t).pc) (sp : (mulDoubled s).reg 2#5 = (mulDoubled t).reg 2#5) :
    ∃ es, BorrowedSailTrace a.protected (mulDoubled s) es (addEntry (mulDoubled s)) ∧
      BorrowedSailTrace b.protected (mulDoubled t) es (addEntry (mulDoubled t)) ∧
      PublicFlow (coreEntryPublicRegisters .addition) (addEntry (mulDoubled s)) (addEntry (mulDoubled t)) := by
  obtain ⟨es, a', b', agree, _⟩ := addCall_sailTracePublic_count first second rs rt pc sp
  exact ⟨es, a', b', agree⟩

end Crypto.Ed25519.PublicKey.RISCV64
