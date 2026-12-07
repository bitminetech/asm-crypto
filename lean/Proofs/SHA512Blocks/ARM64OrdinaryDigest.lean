import Proofs.SHA512Blocks.ARM64OrdinaryPaddingChain
import Proofs.SHA512Blocks.ARM64FinalReference

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word compress)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock hash hash_after_padding)

set_option maxRecDepth 8192 in
theorem ordinaryDigest_reference {base : Word} (call : Invocation base) (i : Fin 64) :
    (finalOutput call.finalEntryState call.lengthWord).mem.read8
      (call.view.readReg64 .x1 + BitVec.ofNat 64 i.val) =
      (Crypto.Reference.SHA512Digest.hash call.message.bytes.data)[i.val].toBitVec := by
  have last := ordinaryLast call
  have loop := ordinaryDigestLoop call
  have result := lastDigest_reference call.lastPad (lastPadBlock call.message.bytes.data) _
    last.paddedPC last.compression (ordinaryLastBlocks call) (ordinaryLastChain call) loop.grants i
  refine (congrArg (fun q : Word => (finalOutput call.finalEntryState call.lengthWord).mem.read8
    (q + BitVec.ofNat 64 i.val)) last.output).symm.trans (result.trans ?_)
  rw [hash_after_padding call.message.bytes.data call.chain rfl]
  exact congrArg (fun n : Nat =>
    (compress (lastPadBlock call.message.bytes.data)
      (if n % 128 < 112 then call.chain else compress (firstPadBlock call.message.bytes.data) call.chain)).bytes[i.val].toBitVec)
    call.lengthValue

end Crypto.SHA512Blocks.ARM64.Caller
