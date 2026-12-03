import Proofs.ChaCha20.RISCV64SailBlockReplay
import Proofs.ChaCha20.RISCV64LinkedExecution

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength CodeLoaded DecodedBytes instructionAt)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff read8_of_cell)
open LeanRV64D

/-- The two linked executable spans used by ChaCha20 XOR and its block call. -/
structure SailLinkedPlacement (base : Addr) (m : Crypto.RISCV64.Memory) : Prop where
  block : ChunkCodePlacement blockInstructions base m
  xor : ChunkCodePlacement xorInstructions (atByte base xorOffset) m

theorem SailLinkedPlacement.keep {base : Addr} {s : CPU} (p : SailLinkedPlacement base s.mem)
    (image : loadedLinked base s) (op : Op)
    (permitted : (op.accesses s).all (Access.permitted s.mem) = true) :
    SailLinkedPlacement base (op.step s).mem ∧ loadedLinked base (op.step s) := by
  have one (chunks : List (Array UInt8)) (address : Addr)
      (initial : ChunkCodePlacement chunks address s.mem)
      (bytes : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) address chunks) :
      ChunkCodePlacement chunks address (op.step s).mem ∧
        CodeLoaded (fun a => UInt8.ofBitVec ((op.step s).mem.read8 a)) address chunks := by
    have stable := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.perm s) (·.x)
      address (byteLength chunks + 2)
    refine ⟨⟨initial.window, by simpa only [Arm64.Memory.canExec, stable] using initial.executable,
      initial.packed⟩, ?_⟩
    intro j inside
    have allowed := (allPerm_true_iff s.mem (·.x) address _).mp initial.executable
      j (Nat.lt_of_lt_of_le inside (Nat.le_add_right _ _))
    have unchanged := op.protected s (address + BitVec.ofNat 64 j) permitted (by simp [allowed])
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ unchanged)).trans (bytes _ inside)
  obtain ⟨block, blockBytes⟩ := one _ _ p.block image.1
  obtain ⟨xor, xorBytes⟩ := one _ _ p.xor image.2
  exact ⟨⟨block, xor⟩, blockBytes, xorBytes⟩

private theorem xor_site {off : Nat} {op : Op}
    (parsed : instructionAt xorCode off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width xorInstructions 0 off op) := by
  unfold instructionAt at parsed
  obtain ⟨sites, code, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, found, decoded⟩ := Option.bind_eq_some_iff.mp lookup
  have entryAt : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some found) (Option.some.inj decoded)
  have member := List.mem_of_find?_eq_some found
  rw [entryAt] at member
  unfold xorCode at code
  exact Crypto.Keccak256.decodedBytes code member

set_option maxRecDepth 12000 in
theorem linked_ast {base : Addr} {s : CPU} {m : Machine} {op : Op}
    (board : ScalarBoard m) (image : loadedLinked base s) (place : SailLinkedPlacement base s.mem)
    (fetched : fetchLinked base s = some op) (even : s.pc.toNat % 2 = 0)
    (blockCert : ∀ (m : Machine) i, DecodeProfile m → i < blockInstructions.length →
      ChunkImageDecodeAt chachaInstruction decodeChunk blockInstructions m i)
    (xorCert : ∀ (m : Machine) i, DecodeProfile m → i < xorInstructions.length →
      ChunkImageDecodeAt chachaInstruction decodeChunk xorInstructions m i) :
    ∃ ast, decodeFetched m (instructionBits s.mem s.pc) = some (op.width, .ok ast m) ∧
      chachaInstruction (op.width, ast) = some op ∧ FetchPlacement s.mem s.pc ∧
      ∃ chunk ∈ blockInstructions ++ xorInstructions, decodeChunk chunk = some op := by
  let off := (s.pc - base).toNat
  have position : s.pc = atByte base off := (address_reconstruct base s.pc).symm
  have decoded : linkedDecode off = some op := by
    cases h : linkedDecode off with
    | none =>
      change (linkedDecode off).bind _ = some op at fetched
      simp [h] at fetched
    | some other => exact (fetch_linked_loaded image position (BitVec.isLt _) h).symm.trans fetched
  cases localBlock : decodeAt off with
  | some blockOp =>
    have same : blockOp = op := Option.some.inj (by simpa only [linkedDecode, localBlock, Option.orElse_some] using decoded)
    obtain ⟨site⟩ := sail_block_site (same ▸ localBlock)
    obtain ⟨packed, footprint⟩ := place.block.site_fetch site position even
    have cert := blockCert m site.before.length board.decode (DecodedBytes.live_chunk site image.1).1
    obtain ⟨ast, h, p⟩ := certified_packed_chunk_fetched site image.1 position packed cert
    have listed : site.bytes ∈ blockInstructions := by
      exact (congrArg (fun xs => site.bytes ∈ xs) site.partition).mpr (by simp)
    exact ⟨ast, h, p, footprint, site.bytes, List.mem_append_left _ listed, site.decoded⟩
  | none =>
    have afterBlock : xorOffset ≤ off := by
      by_contra! early
      simp [linkedDecode, localBlock, if_neg (Nat.not_le_of_gt early)] at decoded
    have atXor : instructionAt xorCode (off - xorOffset) = some op := by
      simpa [linkedDecode, localBlock, afterBlock] using decoded
    obtain ⟨site⟩ := xor_site atXor
    have shifted : s.pc = atByte (atByte base xorOffset) (off - xorOffset) := by
      rw [position, atByte_add, Nat.add_sub_of_le afterBlock]
    obtain ⟨packed, footprint⟩ := place.xor.site_fetch site shifted even
    have cert := xorCert m site.before.length board.decode (DecodedBytes.live_chunk site image.2).1
    obtain ⟨ast, h, p⟩ := certified_packed_chunk_fetched site image.2 shifted packed cert
    have listed : site.bytes ∈ xorInstructions := by
      exact (congrArg (fun xs => site.bytes ∈ xs) site.partition).mpr (by simp)
    exact ⟨ast, h, p, footprint, site.bytes, List.mem_append_right _ listed, site.decoded⟩

end Crypto.ChaCha20.RISCV64
