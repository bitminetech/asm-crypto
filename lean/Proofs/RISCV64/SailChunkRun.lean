import Proofs.RISCV64.SailChunkFetch
import Models.RISCV64SailDecodePoly
import Proofs.HMACSHA256.RISCV64SailProjection

namespace Crypto.RISCV64.SailPort

open Crypto.Keccak256 (DecodedBytes byteLength)

/-- The loaded code has two extra executable bytes available if the final
    instruction is compressed and the word-aligned Ziccif fetch reads past it. -/
structure ChunkCodePlacement (chunks : List (Array UInt8)) (base : Addr) (m : Memory) : Prop where
  window : RAMWindow base (byteLength chunks + 2)
  executable : m.canExec base (byteLength chunks + 2) = true
  packed : ∀ c ∈ chunks, ChunkPacked c

theorem ChunkCodePlacement.site_fetch {α : Type} {decode : Array UInt8 → Option α}
    {width : α → Nat} {chunks : List (Array UInt8)} {base pc : Addr} {m : Memory}
    {off : Nat} {op : α}
    (place : ChunkCodePlacement chunks base m) (site : DecodedBytes decode width chunks 0 off op)
    (position : pc = base + BitVec.ofNat 64 off) (aligned : pc.toNat % 2 = 0) :
    ChunkPacked site.bytes ∧ FetchPlacement m pc := by
  have member : site.bytes ∈ chunks := by
    have partition := site.partition
    exact (congrArg (site.bytes ∈ ·) partition).mpr (List.mem_append.mpr (Or.inr List.mem_cons_self))
  have packed := place.packed _ member
  have low : 2 ≤ site.bytes.size := by
    unfold ChunkPacked at packed
    split at packed <;> omega
  have pos : off = byteLength site.before := by simpa using site.address
  have whole : byteLength chunks = off + site.bytes.size + byteLength site.after := by
    simpa [byteLength, pos, Nat.add_assoc] using congrArg byteLength site.partition
  have fits : off + 4 ≤ byteLength chunks + 2 := by omega
  refine ⟨packed, aligned, ?_, ?_⟩
  · rw [position]
    exact place.window.offset fits (by decide)
  · apply (Crypto.ARM64.Imported.allPerm_true_iff m (·.x) pc 4).mpr
    intro j hj
    rw [position, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (Crypto.ARM64.Imported.allPerm_true_iff m (·.x) _ _).mp place.executable _ (by omega)

end Crypto.RISCV64.SailPort
