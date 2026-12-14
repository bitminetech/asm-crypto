import Proofs.KzgCellChallenge.RISCVRecordData
import Proofs.KzgCellChallenge.HashCall

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Poly1305.RISCV64 (Op execute DataGrants)

def payloadWords (proof : Bool) : Nat := if proof then 6 else 256
def payloadOffset (args : Inputs) (i : Nat) (proof : Bool) : Nat :=
  recordOffset args i + if proof then 2064 else 16

theorem payload_word_count (proof : Bool) : 8 * payloadWords proof = payloadStride proof := by
  cases proof <;> rfl

structure PayloadEffect {image : Image} {base : Addr} (c : Invocation image base)
    (s : CPU) (i : Fin c.args.entries.size) (proof : Bool) : Prop where
  grants : CopyRights s (payloadWords proof)
  count : s.reg 15#5 = BitVec.ofNat 64 (8 * payloadWords proof)
  view : MemoryView c (copies s (payloadWords proof)).mem
  bytes : ByteSpan (copies s (payloadWords proof)).mem
    (c.cpu.reg 12#5 + BitVec.ofNat 64 (payloadOffset c.args i.val proof)) (payloadBytes i proof)
  outside : ∀ p, ¬(regionSlice (c.args.work (c.cpu.reg 12#5))
    (payloadOffset c.args i.val proof) (payloadStride proof)).Contains p →
    (copies s (payloadWords proof)).mem.cells p = s.mem.cells p

theorem payload_effect {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) (i : Fin c.args.entries.size) (proof : Bool)
    (source : s.reg 14#5 = (payloadRegion c.request proof).base + BitVec.ofNat 64 (payloadStride proof * i.val))
    (dest : s.reg 22#5 = c.cpu.reg 12#5 + BitVec.ofNat 64 (payloadOffset c.args i.val proof))
    (count : s.reg 15#5 = BitVec.ofNat 64 (payloadStride proof)) :
    PayloadEffect c s i proof := by
  let src := payloadRegion c.request proof
  let dst := c.args.work (c.cpu.reg 12#5)
  let atSrc := payloadStride proof * i.val
  let atDst := payloadOffset c.args i.val proof
  let words := payloadWords proof
  have positive : 0 < words := by cases proof <;> decide
  have bound : 8 * words < 2 ^ 64 := by cases proof <;> decide
  have countEq : s.reg 15#5 = BitVec.ofNat 64 (8 * words) := (payload_word_count proof).symm ▸ count
  have srcMem : src ∈ c.request.shared := payload_member c.request proof
  have input : src ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := List.mem_append_left _ srcMem
  have output : dst ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by
    simp [dst, exclusive]
  have sourceFits : atSrc + 8 * words ≤ src.bytes := by
    have inside := i.isLt
    cases proof
    · change 2048 * i.val + 2048 ≤ 2048 * c.args.entries.size
      omega
    · change 48 * i.val + 48 ≤ 48 * c.args.entries.size
      omega
  have room : atDst + 8 * words ≤ dst.bytes := by
    have inside := i.isLt
    cases proof
    · change 72 + 48 * c.args.commitments.size + 2112 * i.val + 16 + 2048 ≤ workExtent _ _
      unfold workExtent inputExtent
      omega
    · change 72 + 48 * c.args.commitments.size + 2112 * i.val + 2064 + 48 ≤ workExtent _ _
      unfold workExtent inputExtent
      omega
  have srcAlign := c.geometry.aligned src (List.mem_append_left _ srcMem)
  have dstAlign := c.geometry.aligned dst (List.mem_append_right _ output)
  have srcOff : atSrc % 8 = 0 := by cases proof <;> simp [atSrc, payloadStride, Nat.mul_mod]
  have dstOff : atDst % 8 = 0 := by
    cases proof <;>
      simp [atDst, payloadOffset, recordOffset, Nat.add_mod, Nat.mul_mod]
  have rights := copy_rights view input output atSrc atDst words sourceFits room srcAlign dstAlign
    srcOff dstOff source dest
  have width : (payloadBytes i proof).size = 8 * words := (payload_size i proof).trans (payload_word_count proof).symm
  obtain ⟨next, bytes, outside⟩ := copy_written view input output atSrc atDst words sourceFits room source dest
    positive bound rights countEq _ width (payload_span i proof)
  refine ⟨rights, countEq, next, bytes, ?_⟩
  simpa only [words, atDst, dst, payload_word_count] using outside

end Crypto.Kzg.CellChallenge.RISCV64
