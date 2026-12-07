import Proofs.SHA512Blocks.X86FinalPath

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Block (Block State compress initial)
open Crypto.Reference.SHA512Digest (hash_stages messageBlocks finalBlocks)
open Crypto.SHA512Block.X86_64 (inputHash hashAddress digestAddress finalEmit_reference)

set_option maxRecDepth 8192 in
theorem finalReference {base length : Val} {rights : Authority} {s : Cpu} (g : FinalPlacement base rights s length)
    (message : Array UInt8) (block : Block) (earlier : List Block)
    (assigned : argumentBlocks (snapshot (lastEntry (finalLengthSite s length)) 1#64) = [block])
    (layout : finalBlocks message = earlier ++ [block])
    (initialHash : inputHash (lastEntry (finalLengthSite s length)) =
      ((messageBlocks message ++ earlier).foldl (fun h b => compress b h) initial))
    (context : (lastReturned (finalLengthSite s length)).regs.get .rbx = hashAddress (lastEntry (finalLengthSite s length)))
    (separate : ∀ i j : Fin 8, 64 ≤
      (digestAddress (lastReturned (finalLengthSite s length)) i.val + BitVec.ofNat 64 j.val -
        (lastReturned (finalLengthSite s length)).regs.get .rbp).toNat)
    (i : Fin 64) :
    (finalEmitted (finalLengthSite s length)).mem.read
      ((lastReturned (finalLengthSite s length)).regs.get .rbp + BitVec.ofNat 64 i.val) =
      (Crypto.Reference.SHA512Digest.hash message)[i.val].toBitVec := by
  let prior := ((messageBlocks message ++ earlier).foldl (fun h b => compress b h) initial)
  have last := g.last.result
  have digest := finalEmit_reference (lastReturned (finalLengthSite s length)) last.live separate
    (compress block prior) (fun j => by
      have value := last.digest j
      rw [assigned, initialHash] at value
      rw [digestAddress, context]
      exact value) i
  rw [hash_stages, layout]
  simpa only [prior, List.foldl_append, List.foldl_cons, List.foldl_nil] using digest

end Crypto.SHA512Blocks.X86_64.Caller
