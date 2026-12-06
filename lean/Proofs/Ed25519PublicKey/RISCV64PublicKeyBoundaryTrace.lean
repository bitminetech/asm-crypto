import Proofs.Ed25519PublicKey.RISCV64PublicKeySail
import Proofs.Ed25519PublicKey.RISCV64PublicSegments
import Proofs.Ed25519PublicKey.RISCV64PublicKeyCursors
import Proofs.Ed25519PublicKey.RISCV64PublicKeyCallArgs

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute publicPath public_path PublicFlow decodeChunk checkFragment)
open Crypto.SHA512Block.RISCV64 (SegmentAccess scalar)

private def publicSaveInputs : List Reg := [0, 2, 10, 11]
private def publicSaveOutputs := (publicPath publicKeySaveCode publicSaveInputs).getD []
private def publicExpandOutputs := (publicPath publicKeyExpandCall publicSaveOutputs).getD []
private def publicMulInputs : List Reg := [0, 2]
private def publicMulOutputs := (publicPath publicKeyMultiplyCall publicMulInputs).getD []

private theorem saveFlow : publicPath publicKeySaveCode publicSaveInputs = some publicSaveOutputs := by decide +kernel
private theorem expandFlow : publicPath publicKeyExpandCall publicSaveOutputs = some publicExpandOutputs := by decide +kernel
private theorem mulFlow : publicPath publicKeyMultiplyCall publicMulInputs = some publicMulOutputs := by decide +kernel

set_option maxRecDepth 8192 in
theorem publicKey_expandCall_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : PublicKeyPlacement s) (pt : PublicKeyPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (publicKeyExpandEntry s) ∧
      BorrowedSailTrace b.protected t es (publicKeyExpandEntry t) ∧
      PublicFlow [0, 1, 2, 8, 10, 11] (publicKeyExpandEntry s) (publicKeyExpandEntry t) ∧ es.length ≤ 128 := by
  obtain ⟨_, saveS, saveT, saved, c0⟩ := borrowedSegment_matchedPublic_count ps.save pt.save rs rt
    (by decide +kernel) (by decide +kernel) publicKeySave_decode saveFlow same
  obtain ⟨_, callS, callT, entered, c1⟩ := borrowedSegment_matchedPublic_count ps.expand pt.expand
    (rs.preserved saveS.permissions) (rt.preserved saveT.permissions)
    (by decide +kernel) (by decide +kernel) publicKeyExpand_decode expandFlow saved
  have subset : ∀ r : Reg, r ∈ [0, 2, 8, 10, 11] → r ∈ publicExpandOutputs := by decide +kernel
  refine ⟨_, saveS.append callS, saveT.append callT, ⟨entered.pc, ?_⟩, ?_⟩
  rotate_left
  · simp only [List.length_append, c0, c1]
    decide +kernel
  intro r member
  by_cases link : r = 1#5
  · subst r
    exact (top_expand s).2.trans ((congrArg (· + 10#64) saved.pc).trans (top_expand t).2.symm)
  · exact entered.regs r (subset r (by simpa [link] using member))

set_option maxRecDepth 8192 in
theorem publicKey_expandCall_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : PublicKeyPlacement s) (pt : PublicKeyPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (publicKeyExpandEntry s) ∧
      BorrowedSailTrace b.protected t es (publicKeyExpandEntry t) ∧
      PublicFlow [0, 1, 2, 8, 10, 11] (publicKeyExpandEntry s) (publicKeyExpandEntry t) := by
  obtain ⟨es, a, b, f, _⟩ := publicKey_expandCall_sailTracePublic_count ps pt rs rt same
  exact ⟨es, a, b, f⟩

set_option maxRecDepth 8192 in
theorem publicKey_multiplyCall_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : PublicKeyPlacement s) (pt : PublicKeyPlacement t)
    (rs : ScopedPermissions a (publicKeyExpanded s).mem) (rt : ScopedPermissions b (publicKeyExpanded t).mem)
    (same : PublicFlow [0, 2] (publicKeyExpanded s) (publicKeyExpanded t)) :
    ∃ es, BorrowedSailTrace a.protected (publicKeyExpanded s) es (publicKeyMultiplyEntry s) ∧
      BorrowedSailTrace b.protected (publicKeyExpanded t) es (publicKeyMultiplyEntry t) ∧
      PublicFlow [0, 2, 10, 11, 12] (publicKeyMultiplyEntry s) (publicKeyMultiplyEntry t) ∧ es.length ≤ 128 := by
  obtain ⟨_, callS, callT, entered, c0⟩ := borrowedSegment_matchedPublic_count ps.multiply pt.multiply rs rt
    (by decide +kernel) (by decide +kernel) publicKeyMultiply_decode mulFlow same
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ publicMulOutputs := by decide +kernel
  refine ⟨_, callS, callT, ⟨entered.pc, ?_⟩, ?_⟩
  rotate_left
  · rw [c0]
    decide +kernel
  intro r member
  by_cases table : r = 12#5
  · subst r
    exact (publicKeyMultiply_callArgs s).2.2.1.trans
      ((congrArg (· + 6410#64) same.pc).trans (publicKeyMultiply_callArgs t).2.2.1.symm)
  · exact entered.regs r (subset r (by simpa [table] using member))

set_option maxRecDepth 8192 in
theorem publicKey_multiplyCall_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : PublicKeyPlacement s) (pt : PublicKeyPlacement t)
    (rs : ScopedPermissions a (publicKeyExpanded s).mem) (rt : ScopedPermissions b (publicKeyExpanded t).mem)
    (same : PublicFlow [0, 2] (publicKeyExpanded s) (publicKeyExpanded t)) :
    ∃ es, BorrowedSailTrace a.protected (publicKeyExpanded s) es (publicKeyMultiplyEntry s) ∧
      BorrowedSailTrace b.protected (publicKeyExpanded t) es (publicKeyMultiplyEntry t) ∧
      PublicFlow [0, 2, 10, 11, 12] (publicKeyMultiplyEntry s) (publicKeyMultiplyEntry t) := by
  obtain ⟨es, a, b, f, _⟩ := publicKey_multiplyCall_sailTracePublic_count ps pt rs rt same
  exact ⟨es, a, b, f⟩

private def publicEncodeInputs : List Reg := [0, 2, 8]
private def publicEncodeOutputs := (publicPath publicKeyEncodeCall publicEncodeInputs).getD []
private theorem encodeFlow : publicPath publicKeyEncodeCall publicEncodeInputs = some publicEncodeOutputs := by decide +kernel

set_option maxRecDepth 8192 in
theorem publicKey_encodeCall_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : PublicKeyPlacement s) (pt : PublicKeyPlacement t)
    (rs : ScopedPermissions a (publicKeyMultiplied s).mem) (rt : ScopedPermissions b (publicKeyMultiplied t).mem)
    (same : PublicFlow [0, 2, 8] (publicKeyMultiplied s) (publicKeyMultiplied t)) :
    ∃ es, BorrowedSailTrace a.protected (publicKeyMultiplied s) es (publicKeyEncodeEntry s) ∧
      BorrowedSailTrace b.protected (publicKeyMultiplied t) es (publicKeyEncodeEntry t) ∧
      PublicFlow [0, 1, 2, 10, 11] (publicKeyEncodeEntry s) (publicKeyEncodeEntry t) ∧ es.length ≤ 128 := by
  obtain ⟨_, callS, callT, entered, c0⟩ := borrowedSegment_matchedPublic_count ps.encode pt.encode rs rt
    (by decide +kernel) (by decide +kernel) publicKeyEncode_decode encodeFlow same
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ publicEncodeOutputs := by decide +kernel
  refine ⟨_, callS, callT, ⟨entered.pc, ?_⟩, ?_⟩
  rotate_left
  · rw [c0]
    decide +kernel
  intro r member
  by_cases link : r = 1#5
  · subst r
    exact (top_encode s).2.trans ((congrArg (· + 8#64) same.pc).trans (top_encode t).2.symm)
  · exact entered.regs r (subset r (by simpa [link] using member))

set_option maxRecDepth 8192 in
theorem publicKey_encodeCall_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : PublicKeyPlacement s) (pt : PublicKeyPlacement t)
    (rs : ScopedPermissions a (publicKeyMultiplied s).mem) (rt : ScopedPermissions b (publicKeyMultiplied t).mem)
    (same : PublicFlow [0, 2, 8] (publicKeyMultiplied s) (publicKeyMultiplied t)) :
    ∃ es, BorrowedSailTrace a.protected (publicKeyMultiplied s) es (publicKeyEncodeEntry s) ∧
      BorrowedSailTrace b.protected (publicKeyMultiplied t) es (publicKeyEncodeEntry t) ∧
      PublicFlow [0, 1, 2, 10, 11] (publicKeyEncodeEntry s) (publicKeyEncodeEntry t) := by
  obtain ⟨es, a, b, f, _⟩ := publicKey_encodeCall_sailTracePublic_count ps pt rs rt same
  exact ⟨es, a, b, f⟩

private def retPrefix := publicKeyReturnCode.dropLast

private theorem returnPublic {s t : CPU} (same : PublicFlow [0, 2] s t) :
    observePolyCode publicKeyReturnCode s = observePolyCode publicKeyReturnCode t := by
  have split : publicKeyReturnCode = retPrefix ++ [scalar .ret 2] := by decide +kernel
  rw [split]
  exact scalarReturn_observedPublic same (by decide +kernel)

set_option maxRecDepth 8192 in
theorem publicKey_return_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : PublicKeyPlacement s) (pt : PublicKeyPlacement t)
    (rs : ScopedPermissions a (publicKeyEncoded s).mem) (rt : ScopedPermissions b (publicKeyEncoded t).mem)
    (same : PublicFlow [0, 2] (publicKeyEncoded s) (publicKeyEncoded t)) :
    ∃ es, BorrowedSailTrace a.protected (publicKeyEncoded s) es (publicKeyReturned s) ∧
      BorrowedSailTrace b.protected (publicKeyEncoded t) es (publicKeyReturned t) ∧ es.length ≤ 128 := by
  have observed := returnPublic same
  have returnS := borrowedSegment_observed ps.ret (by decide +kernel) (by decide +kernel) publicKeyReturn_decode rs
  have returnT := borrowedSegment_observed pt.ret (by decide +kernel) (by decide +kernel) publicKeyReturn_decode rt
  refine ⟨_, returnS, observed.symm ▸ returnT, ?_⟩
  rw [observePolyCode_length]
  decide +kernel

set_option maxRecDepth 8192 in
theorem publicKey_return_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : PublicKeyPlacement s) (pt : PublicKeyPlacement t)
    (rs : ScopedPermissions a (publicKeyEncoded s).mem) (rt : ScopedPermissions b (publicKeyEncoded t).mem)
    (same : PublicFlow [0, 2] (publicKeyEncoded s) (publicKeyEncoded t)) :
    ∃ es, BorrowedSailTrace a.protected (publicKeyEncoded s) es (publicKeyReturned s) ∧
      BorrowedSailTrace b.protected (publicKeyEncoded t) es (publicKeyReturned t) := by
  obtain ⟨es, a, b, _⟩ := publicKey_return_sailTracePublic_count ps pt rs rt same
  exact ⟨es, a, b⟩

end Crypto.Ed25519.PublicKey.RISCV64
