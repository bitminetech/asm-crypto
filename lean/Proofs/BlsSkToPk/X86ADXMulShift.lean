import Proofs.BlsSkToPk.X86ADXMulStatic

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Mul.Standard.X86_64 (childWorkspace work_slice saved_slice owned_slice link_slice
  work_inside_owned saved_inside_owned capture_frame loaded_from_cells pool_words_from_cells pool_inverse_from_cells
  clippedAuthority clipped_code_authority clipped_scoped clipped_readable clipped_writable)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000



open Crypto.BlsSkToPk.X86_64 (AtMul layoutAt)

theorem SkStatic.shift {base entry : Val} {s t : Cpu} {a : Authority} (r : SkStatic base s a)
    (h : AtMul entry s t) (good : (layoutAt s).Good) (live : s.ms = none)
    (apart : ∀ p, imageAt base p ∨ literalAt base p → ¬(layoutAt s).area.Contains p) :
    SkStatic base t a := by
  have keep (p : Val) (hit : imageAt base p ∨ literalAt base p) :
      (byteView t.mem).cells p = (byteView s.mem).cells p := by
    simp only [byteView, Arm64.Memory.ofFn, h.outside good live p (apart p hit)]
  refine ⟨fun i => loaded_from_cells (r.loaded i) (r.imageValid i) (fun p x => keep p (.inl ⟨i,x⟩)),
    r.imageValid,r.codeAccess,r.doublePoolValid,r.addPoolValid,r.oneValid,r.literalRead,
    ?_,?_,?_,?_,?_,r.doubleTarget,r.addTarget,r.doubleCallee,r.doubleResume,r.addCallee,r.addResume,
    r.addDouble,r.addSelector,r.doubleReturn,r.selectorReturn⟩
  · intro op
    exact (pool_words_from_cells (s := s) (t := t) (r.doublePoolValid op) (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56))
      (fun p x => keep p (.inr (.inl ⟨op,x⟩)))).trans (r.doubleModulus op)
  · intro op
    exact (pool_words_from_cells (s := s) (t := t) (r.addPoolValid op) (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56))
      (fun p x => keep p (.inr (.inr (.inl ⟨op,x⟩))))).trans (r.addModulus op)
  · exact (pool_inverse_from_cells (s := s) (t := t) (r.doublePoolValid .mul) rfl
      (fun p x => keep p (.inr (.inl ⟨.mul,x⟩)))).trans r.doubleInverse
  · exact (pool_inverse_from_cells (s := s) (t := t) (r.addPoolValid .mul) rfl
      (fun p x => keep p (.inr (.inr (.inl ⟨.mul,x⟩))))).trans r.addInverse
  · rw [pool_words_from_cells (s := s) (t := t) r.oneValid (by decide : 48 ≤ 48)
      (fun p x => keep p (.inr (.inr (.inr x))))]
    exact r.one

end Crypto.BlsG1Mul.Standard.X86_64.ADX
