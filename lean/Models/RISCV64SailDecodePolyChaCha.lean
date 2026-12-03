import Models.RISCV64SailDecodePoly

namespace Crypto.RISCV64.SailPort

open LeanRV64D

theorem polyInstruction_of_chachaInstruction {decoded : Nat × instruction}
    {op : Crypto.ChaCha20.RISCV64.Op} (h : chachaInstruction decoded = some op) :
    polyInstruction decoded = some (.core op) := by
  rcases decoded with ⟨width, ast⟩
  unfold polyInstruction
  split
  all_goals first
    | rw [h]; rfl
    | subst_vars; cases h

/-- The linked AEAD image uses the Poly parser for its ChaCha routines. Check
that both existing parsers agree on those actual instruction chunks. -/
def polyChaChaLegacyAgreement (chunks : List (Array UInt8)) : Bool :=
  chunks.all fun chunk =>
    decide (Crypto.Poly1305.RISCV64.decodeChunk chunk =
      (Crypto.ChaCha20.RISCV64.decodeChunk chunk).map Crypto.Poly1305.RISCV64.Op.core)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem polyChaChaBlockLegacyAgreement :
    polyChaChaLegacyAgreement Crypto.ChaCha20.RISCV64.blockInstructions = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem polyChaChaXorLegacyAgreement :
    polyChaChaLegacyAgreement Crypto.ChaCha20.RISCV64.xorInstructions = true := by
  decide +kernel

theorem ChunkImageDecodeAt.poly_of_chacha {chunks : List (Array UInt8)}
    {s : RegisterMachine} {idx : Nat} (idxInChunks : idx < chunks.length)
    (agree : polyChaChaLegacyAgreement chunks = true)
    (chacha : ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk chunks s idx) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk chunks s idx := by
  obtain ⟨width, ast, op, hdecode, hproject, hlegacy⟩ := chacha
  have member : chunks[idx]! ∈ chunks := by
    rw [getElem!_pos chunks idx idxInChunks]
    exact List.getElem_mem idxInChunks
  have both := List.all_eq_true.mp agree chunks[idx]! member
  simp only [decide_eq_true_eq] at both
  exact ⟨width, ast, .core op, hdecode, polyInstruction_of_chachaInstruction hproject,
    both.trans (congrArg (Option.map Crypto.Poly1305.RISCV64.Op.core) hlegacy)⟩

end Crypto.RISCV64.SailPort
