import Proofs.SHA512Blocks.RISCV64FinalPath
import Proofs.SHA512Block.RISCV64SeedOutputReference

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Reference.SHA512Block (Block State compress initial)
open Crypto.Reference.SHA512Blocks (readState compressBlocks)
open Crypto.Reference.SHA512Digest (hash_stages messageBlocks finalBlocks)
open Crypto.SHA512Block.RISCV64

private theorem digestReset (s : CPU) : (execute resetIndexCode s).reg 5#5 = 0#64 ∧ (execute resetIndexCode s).mem = s.mem := by
  refine ⟨?_, rfl⟩
  simp (config := {decide := true}) [resetIndexCode, execute, scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  exact Crypto.RISCV64.reg_zero s

set_option maxRecDepth 8192 in
theorem finalReference (s : CPU) (g : LastPlacement s) (message : Array UInt8) (block : Block) (earlier : List Block)
    (assigned : argumentBlocks (snapshot (lastEntry s) 1#64) = [block])
    (layout : finalBlocks message = earlier ++ [block])
    (initialHash : readState (snapshot (lastEntry s) 1#64).state =
      ((messageBlocks message ++ earlier).foldl (fun h b => compress b h) initial))
    (context : (lastDigest s).reg 8#5 = (lastEntry s).reg 10#5)
    (disjoint : DigestDisjoint (lastDigest s)) (i : Fin 64) :
    (emitted s).mem.read8 ((lastDigest s).reg 9#5 + BitVec.ofNat 64 i.val) =
      (Crypto.Reference.SHA512Digest.hash message)[i.val].toBitVec := by
  let prior := ((messageBlocks message ++ earlier).foldl (fun h b => compress b h) initial)
  let ready := lastDigest s
  have reset := digestReset (lastReturned s)
  have outputView : DigestEmitView ready (emitted s) 8 := emitDigest_effect ready reset.1 disjoint 8 (by decide)
  have output := digestOutput_reference ready (emitted s) (compress block prior) outputView (fun j => by
    have word := (g.compressor.reference j).2
    change (lastReturned s).mem.read64 ((lastEntry s).reg 10#5 + wordOffset j.val) =
      (compressBlocks (readState (snapshot (lastEntry s) 1#64).state)
        (argumentBlocks (snapshot (lastEntry s) 1#64))).words.get j at word
    rw [assigned, initialHash] at word
    have mem : ready.mem = (lastReturned s).mem := reset.2
    rw [hashValue, hashSlot, context, mem]
    exact word) i
  rw [hash_stages, layout]
  simpa only [prior, List.foldl_append, List.foldl_cons, List.foldl_nil] using output

end Crypto.SHA512Blocks.RISCV64.Caller
