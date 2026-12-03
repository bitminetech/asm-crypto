import Proofs.RISCV64.SailAcceptedOffsetRows

namespace Crypto.RISCV64.SailPort
open LeanRV64D
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private def staticCheck (off : Nat) : Bool :=
  match decodeAt off with
  | none => true
  | some i => (checkedSHA256Starts ++ shaExtraOffsets).contains off && validOperands i.op

private theorem chunk0 : (List.range' 0 64).all staticCheck = true := by
  decide +kernel

private theorem chunk1 : (List.range' 64 64).all staticCheck = true := by
  decide +kernel

private theorem chunk2 : (List.range' 128 64).all staticCheck = true := by
  decide +kernel

private theorem chunk3 : (List.range' 192 64).all staticCheck = true := by
  decide +kernel

private theorem chunk4 : (List.range' 256 64).all staticCheck = true := by
  decide +kernel

private theorem chunk5 : (List.range' 320 64).all staticCheck = true := by
  decide +kernel

private theorem chunk6 : (List.range' 384 64).all staticCheck = true := by
  decide +kernel

private theorem chunk7 : (List.range' 448 64).all staticCheck = true := by
  decide +kernel

private theorem chunk8 : (List.range' 512 64).all staticCheck = true := by
  decide +kernel

private theorem chunk9 : (List.range' 576 64).all staticCheck = true := by
  decide +kernel

private theorem chunk10 : (List.range' 640 64).all staticCheck = true := by
  decide +kernel

private theorem chunk11 : (List.range' 704 64).all staticCheck = true := by
  decide +kernel

private theorem chunk12 : (List.range' 768 64).all staticCheck = true := by
  decide +kernel

private theorem chunk13 : (List.range' 832 64).all staticCheck = true := by
  decide +kernel

private theorem chunk14 : (List.range' 896 64).all staticCheck = true := by
  decide +kernel

private theorem chunk15 : (List.range' 960 64).all staticCheck = true := by
  decide +kernel

private theorem chunk16 : (List.range' 1024 64).all staticCheck = true := by
  decide +kernel

private theorem checkedChunk (k : Nat) (bound : k < 17) :
    (List.range' (k * 64) 64).all staticCheck = true := by
  have splitCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
  rcases splitCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16

/-- A successful legacy SHA decode at any admitted offset has a corresponding
Sail byte decoder certificate and valid operands. Unlike the standalone
first-return theorem, the statement does not assume a boundary invariant. -/
theorem sha_certificate_at_accepted (m : RegisterMachine) (profile : DecodeProfile m)
    {off : Nat} {i : Instruction} (legacy : decodeAt off = some i) :
    SHAImageDecodeAt m off ∧ validOperands i.op = true := by
  have min : off + 2 ≤ codeEnd := by
    by_contra outside
    simp [decodeAt, decodeBytes, guard, Bind.bind, Option.bind, outside] at legacy
  have upper : codeEnd = 0x416 := rfl
  have bound : off / 64 < 17 := by omega
  have member : off ∈ List.range' (off / 64 * 64) 64 := by
    simpa only [List.mem_range'_1] using (show off / 64 * 64 ≤ off ∧ off < off / 64 * 64 + 64 by omega)
  have checked := List.all_eq_true.mp (checkedChunk (off / 64) bound) off member
  simp only [staticCheck, legacy, Bool.and_eq_true] at checked
  obtain ⟨found, valid⟩ := checked
  refine ⟨?_, valid⟩
  rcases List.mem_append.mp (List.contains_iff_mem.mp found) with start | extra
  · exact sha256DecodeAtStarts m profile off start
  · exact shaExtraDecode m profile off extra

end Crypto.RISCV64.SailPort
