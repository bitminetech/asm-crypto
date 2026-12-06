import Proofs.Ed25519PublicKey.RISCV64PointMulLoopPublicTrace
import Proofs.Ed25519PublicKey.RISCV64PointMulSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Access Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute publicPath public_path PublicFlow)
open Crypto.SHA512Block.RISCV64 (scalar)

private def entryPublicRegisters : List Reg := [0, 2, 10, 11, 12]

private theorem entryRegisters (known : List Reg)
    (checked : publicPath pointMulEntryCode entryPublicRegisters = some known) :
    2#5 ∈ known ∧ 8#5 ∈ known ∧ 9#5 ∈ known ∧ 18#5 ∈ known := by
  have h : ((publicPath pointMulEntryCode entryPublicRegisters).any
      (fun rs => rs.contains 2#5 && rs.contains 8#5 && rs.contains 9#5 && rs.contains 18#5)) = true := by
    decide +kernel
  simpa only [checked, Option.any_some, Bool.and_eq_true, List.contains_iff_mem, and_assoc] using h

private theorem entryExists : (publicPath pointMulEntryCode entryPublicRegisters).isSome = true := by
  decide +kernel

private def outputPublicRegisters : List Reg := [0, 2, 8]

private theorem outputExists : ((publicPath (pointOutputCode 16) outputPublicRegisters).any (·.contains 2#5)) = true := by
  decide +kernel

private theorem returnObserveAppend (a b : List Op) (s : CPU) :
    observePolyCode (a ++ b) s = observePolyCode a s ++ observePolyCode b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observePolyCode, ih, execute, List.foldl_cons]

private def mulReturnPrefix := pointMulReturnCode.dropLast

private theorem returnPublic {s t : CPU} (same : PublicFlow [0, 2] s t) :
    observePolyCode pointMulReturnCode s = observePolyCode pointMulReturnCode t := by
  have split : pointMulReturnCode = mulReturnPrefix ++ [scalar .ret 2] := by decide +kernel
  have defined : (publicPath mulReturnPrefix [0, 2]).isSome = true := by decide +kernel
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp defined
  obtain ⟨events, exit⟩ := public_path checked same
  have common := (observePoly_eq mulReturnPrefix s).trans (events.trans (observePoly_eq mulReturnPrefix t).symm)
  have tail (u : CPU) : observePolyCode [scalar .ret 2] u = [[Access.fetch u.pc 2]] := rfl
  rw [split, returnObserveAppend, returnObserveAppend, common, tail, tail, exit.pc]

private theorem entryTrace {s t : CPU} {a b : BorrowScope}
    (ps : PointMulPlacement s) (pt : PointMulPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow entryPublicRegisters s t) :
    ∃ es, BorrowedSailTrace a.protected s es (pointMulEntry s) ∧
      BorrowedSailTrace b.protected t es (pointMulEntry t) ∧
      MulLoopPublicMatch (pointMulEntry s) (pointMulEntry t) ∧
      (pointMulEntry s).reg 8#5 = (pointMulEntry t).reg 8#5 ∧ es.length = pointMulEntryCode.length := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp entryExists
  obtain ⟨hs, hd, current, count⟩ := entryRegisters _ h
  obtain ⟨events, out⟩ := public_path h same
  have observed := (observePoly_eq pointMulEntryCode s).trans (events.trans (observePoly_eq pointMulEntryCode t).symm)
  have fromS := borrowedSegment_observed ps.entry pointMulEntry_decodes entry_valid entry_decode rs
  have fromT := borrowedSegment_observed pt.entry pointMulEntry_decodes entry_valid entry_decode rt
  exact ⟨_, fromS, observed.symm ▸ fromT, ⟨out.pc, out.regs _ hs, out.regs _ current, out.regs _ count⟩, out.regs _ hd, observePolyCode_length _ _⟩

private theorem outputTrace {s t : CPU} {a b : BorrowScope}
    (ps : PointMulPlacement s) (pt : PointMulPlacement t)
    (rs : ScopedPermissions a (mulComputed s).mem) (rt : ScopedPermissions b (mulComputed t).mem)
    (same : PublicFlow outputPublicRegisters (mulComputed s) (mulComputed t)) :
    ∃ es, BorrowedSailTrace a.protected (mulComputed s) es (mulReturned s) ∧
      BorrowedSailTrace b.protected (mulComputed t) es (mulReturned t) ∧ es.length ≤ 128 := by
  have h := outputExists
  cases resolved : publicPath (pointOutputCode 16) outputPublicRegisters with
  | none => simp [resolved] at h
  | some regs =>
    have stack : 2#5 ∈ regs := by simpa only [resolved, Option.any_some, List.contains_iff_mem] using h
    obtain ⟨events, out⟩ := public_path resolved same
    have observed := (observePoly_eq _ (mulComputed s)).trans (events.trans (observePoly_eq _ (mulComputed t)).symm)
    have copyS := borrowedSegment_observed ps.output (by decide +kernel) (by decide +kernel) output_decode rs
    have copyT := borrowedSegment_observed pt.output (by decide +kernel) (by decide +kernel) output_decode rt
    have copied : PublicFlow [0, 2] (mulCopied s) (mulCopied t) := by
      refine ⟨out.pc, ?_⟩
      intro r present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl
      · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · exact out.regs _ stack
    have finish := returnPublic copied
    have tailS := borrowedSegment_observed ps.ret (by decide +kernel) (by decide +kernel) return_decode
      (rs.preserved copyS.permissions)
    have tailT := borrowedSegment_observed pt.ret (by decide +kernel) (by decide +kernel) return_decode
      (rt.preserved copyT.permissions)
    exact ⟨_, copyS.append tailS, (observed.symm ▸ copyT).append (finish.symm ▸ tailT),
      by simp only [List.length_append, observePolyCode_length]; decide +kernel⟩

set_option maxRecDepth 8192 in
theorem pointMul_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : PointMulPlacement s) (pt : PointMulPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11, 12] s t)
    (gs : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry s) i))
    (gt : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry t) i)) :
    ∃ es, BorrowedSailTrace a.protected s es (mulReturned s) ∧
      BorrowedSailTrace b.protected t es (mulReturned t) ∧ es.length ≤ 256 * 262976 + 256 := by
  obtain ⟨_, enterS, enterT, common, destination, entryCount⟩ := entryTrace ps pt rs rt same
  obtain ⟨_, loopS, loopT, ended, loopCount⟩ := mulLoop_sailTracePublic_count
    (rs.preserved enterS.permissions) (rt.preserved enterT.permissions) common 256 ps.loop pt.loop gs gt
  have preS := enterS.append loopS
  have preT := enterT.append loopT
  have dst : (mulComputed s).reg 8#5 = (mulComputed t).reg 8#5 :=
    (mulLoop_keeps (pointMulEntry s) 8#5 (.inl rfl) 256 gs).trans
      (destination.trans (mulLoop_keeps (pointMulEntry t) 8#5 (.inl rfl) 256 gt).symm)
  have flow : PublicFlow outputPublicRegisters (mulComputed s) (mulComputed t) := by
    refine ⟨ended.pc, ?_⟩
    intro r present
    simp only [outputPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact ended.stack
    · exact dst
  obtain ⟨_, exitS, exitT, exitCount⟩ := outputTrace ps pt (rs.preserved preS.permissions) (rt.preserved preT.permissions) flow
  exact ⟨_, preS.append exitS, preT.append exitT,
    by
      have entryBound : pointMulEntryCode.length ≤ 128 := by decide +kernel
      simp only [List.length_append, entryCount]
      omega⟩

set_option maxRecDepth 8192 in
theorem pointMul_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : PointMulPlacement s) (pt : PointMulPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11, 12] s t)
    (gs : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry s) i))
    (gt : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry t) i)) :
    ∃ es, BorrowedSailTrace a.protected s es (mulReturned s) ∧
      BorrowedSailTrace b.protected t es (mulReturned t) := by
  obtain ⟨es, a', b', _⟩ := pointMul_sailTracePublic_count ps pt rs rt same gs gt
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.RISCV64
