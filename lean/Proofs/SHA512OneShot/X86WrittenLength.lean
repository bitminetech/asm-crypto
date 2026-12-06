import Proofs.SHA512OneShot.X86LengthEncoding
import Proofs.SHA512OneShot.LengthOctets
import Mathlib.Tactic.IntervalCases

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.SHA512Block.X86_64 (finalLengthReady finalLengthDone finalLengthStore_effect)
open Crypto.X86_64 (byteView byteView_write64)

private theorem swapWord (value : BitVec 64) :
    Value.bswap .q value = Arm64.rev64 value := by
  unfold Value.bswap Value.byteRev Arm64.rev64
  simp only [Value.trunc_q, Size.bytes, show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,
    List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro i within
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
  interval_cases i <;> simp (config := {decide := true})

theorem finalLength_memory (s : Cpu) (count : Val) (running : s.ms = none)
    (stored : s.mem.readSize .q (s.regs.get .rbx + 64#64) = count) :
    byteView (finalLengthDone s).mem = encodedLengthMemory (byteView s.mem) (s.regs.get .r12 + 112#64) count := by
  let read := finalLengthReady s
  have before := lengthRead_effect s running count stored
  have writes := finalLengthStore_effect read before.live
  rw [show (finalLengthDone s).mem = _ from writes.memory, byteView_write64, byteView_write64,
    show read.mem = _ from before.memory, show read.regs.get .r12 = _ from before.base,
    show read.regs.get .rdx = _ from before.hi, show read.regs.get .rax = _ from before.lo,
    swapWord, swapWord,
    encodedLengthMemory, BitVec.add_assoc]
  rfl

end Crypto.SHA512OneShot.X86_64
