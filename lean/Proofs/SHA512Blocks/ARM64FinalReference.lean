import Proofs.SHA512Blocks.ARM64FinalPath
import Proofs.SHA512Blocks.ARM64SeedDigest

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Block Word State compress)
open Crypto.Reference.SHA512Digest (hash_stages messageBlocks finalBlocks)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Block.ARM64 (DigestOutputGrant emitDigest emitDigest_reference inputHash)

set_option maxRecDepth 8192 in
theorem lastDigest_reference {base : Word} (s : Arm64.State) (block : Block) (prior : State)
    (atLength : s.pc = base + 152#64) (core : Subcall (shortEntry s) 1#64)
    (assigned : argumentBlocks (snapshot (shortEntry s) 1#64) = [block])
    (state : inputHash (shortEntry s) = prior) (output : DigestOutputGrant (digestStart s)) (i : Fin 64) :
    (emitDigest (digestStart s) 8).mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 i.val) =
      (compress block prior).bytes[i.val].toBitVec := by
  have ptr := digestStart_pointers s atLength core
  have word (j : Fin 8) := core.result.hash j
  have reset (t : Arm64.State) : (Crypto.ARM64.Imported.runDecoded digestReset t).mem = t.mem := rfl
  have memory : (digestStart s).mem = (shortReturned s).mem := reset (shortReturned s)
  have result := emitDigest_reference (digestStart s) output (compress block prior) (fun j => by
    rw [memory, ptr.1, wordOffset]
    have value := word j
    rw [assigned, state] at value
    exact value) i
  exact (congrArg (fun target => (emitDigest (digestStart s) 8).mem.read8
    (target + BitVec.ofNat 64 i.val)) ptr.2).symm.trans result

set_option maxRecDepth 8192 in
theorem finalReference {base length : Word} (s : Arm64.State) (message : Array UInt8) (block : Block) (earlier : List Block)
    (atLength : (paddedFinal s length).pc = base + 152#64)
    (g : FinalPlacement s length)
    (assigned : argumentBlocks (snapshot (shortEntry (paddedFinal s length)) 1#64) = [block])
    (layout : finalBlocks message = earlier ++ [block])
    (state : inputHash (shortEntry (paddedFinal s length)) =
      ((messageBlocks message ++ earlier).foldl (fun h b => compress b h) Crypto.Reference.SHA512Block.initial))
    (i : Fin 64) :
    (finalOutput s length).mem.read8 ((paddedFinal s length).readReg64 .x20 + BitVec.ofNat 64 i.val) =
      (Crypto.Reference.SHA512Digest.hash message)[i.val].toBitVec := by
  have endPhase := lastDigest_reference (paddedFinal s length) block _ atLength g.last assigned state g.digest i
  rw [hash_stages, layout]
  simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using endPhase

end Crypto.SHA512Blocks.ARM64.Caller
