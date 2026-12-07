import Proofs.SHA512Blocks.X86Equal

namespace Crypto.SHA512Blocks.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.SHA512Block.X86_64 (BlockReplay CompressionPublicMatch)
open Crypto.ChaCha20 (readBytes)

def snapshot (s : Cpu) (count : Val) : Arguments :=
  ⟨count, readBytes (byteView s.mem) (addresses s).data (128 * count.toNat),
    readBytes (byteView s.mem) (addresses s).hash 64⟩

abbrev Subcall (s : Cpu) (count : Val) := NativeMemory s (snapshot s count)

theorem Subcall.result {s : Cpu} {count : Val} (m : Subcall s count) :
    CompressorResult s (returned count.toNat s) (argumentBlocks (snapshot s count)) := by
  have result := runCompressor_result s (argumentBlocks (snapshot s count)) (inputFromEntry m.entry)
  rw [length_args] at result
  exact result

private theorem countedLen {s : Cpu} {count : Val} (m : Subcall s count) :
    (counted s).regs.get .rdx = BitVec.ofNat 64 (argumentBlocks (snapshot s count)).length := by
  have ready := entryCompression m.entry
  rw [counted_view _ ready.live ready.countAway]
  change ((_ : Regs).set .rdx _).get .rdx = _
  rw [Regs.get_set_same]
  exact ready.value

set_option maxRecDepth 8192 in
theorem Subcall.publicTrace {s t : Cpu} {count : Val} (m : Subcall s count) (n : Subcall t count)
    (same : CompressionPublicMatch s t) (countAddress : s.regs.get .rdx = t.regs.get .rdx) :
    ∃ (ops : List Instr) (events : List Event),
      BlockReplay s.rip (authority s (snapshot s count)) s ops events (returned count.toNat s) ∧
      BlockReplay s.rip (authority t (snapshot t count)) t ops events (returned count.toNat t) ∧
      events.length ≤ 10008 * count.toNat + 32 := by
  let left := argumentBlocks (snapshot s count)
  let right := argumentBlocks (snapshot t count)
  have sizeS : left.length = count.toNat := length_args _
  have sizeT : right.length = count.toNat := length_args _
  have siteT : CompressorPlacement s.rip (authority t (snapshot t count)) right.length t :=
    cast (congrArg (fun base => CompressorPlacement base (authority t (snapshot t count)) right.length t)
      same.unpack.pc.symm) (nativePlacement n)
  have xs := inputFromEntry m.entry
  have ys := inputFromEntry n.entry
  obtain ⟨ops, events, first, second, bound⟩ := runCompressor_tracePublic left right (sizeS.trans sizeT.symm)
    (nativePlacement m) siteT xs.ready ys.ready same xs.live ys.live countAddress (countedLen m) (countedLen n)
    (fun _ => canonicalOff m.entry 1115 (by decide)) (fun _ => canonicalOff n.entry 1115 (by decide))
  rw [sizeS] at first bound
  rw [sizeT] at second
  exact ⟨ops, events, first, second, bound⟩

end Crypto.SHA512Blocks.X86_64
