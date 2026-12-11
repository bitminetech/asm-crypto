import Proofs.SHA512Update.X86UnalignedResult
import Proofs.SHA512Update.X86FreshReference

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (LinkedPath)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)
open Crypto.Reference.SHA512Update (ethLibChain updateByteList)
open Crypto.X86_64 (byteView)

theorem CallerMemory.serial_result {base rights s message extent}
    (caller : CallerMemory base rights s message extent)
    (fit : (readInput (byteView s.mem) (s.regs.get .rdi)).count.toNat + message.bytes.size < 2^64) :
    let ctx := s.regs.get .rdi
    let input := readInput (byteView s.mem) ctx
    ∃ staged out, LinkedPath (base - 176#64) rights s out ∧ ReturnResult s staged out ∧
      StateMatches (byteView out.mem) ctx (updateByteList input message fit).2 ∧
      (readInput (byteView out.mem) ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.read p = s.mem.read p) := by
  dsimp only
  by_cases empty : updateCountWord s &&& 127#64 = 0#64
  · by_cases short : updateLengthWord s >>> 7 = 0#64
    · exact ⟨_, _, caller.fresh_short_update empty short fit⟩
    · exact ⟨_, _, caller.fresh_direct_update empty short fit⟩
  · by_cases short : fillCount s + (updateLengthWord s).toNat < 128
    · exact ⟨_, _, caller.partial_refill_update empty short fit⟩
    · have enough := Nat.le_of_not_gt short
      by_cases aligned : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 = 0#64
      · exact ⟨_, _, caller.aligned_refill_update empty enough aligned fit⟩
      · exact ⟨_, _, caller.unaligned_refill_update empty enough aligned fit⟩

end Crypto.SHA512Update.X86_64
