import Proofs.BlsFastAggregateVerifyCached.X86Publish

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Publish

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.X86_64 (Steady src dst keyTested key_test copyWord keyMove key_move storeStatus tag_effect copy_prefix)
open Crypto.BlsFp12Conjugate (copyWords)

open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
def pointMove := pointHead ++ (List.replicate 12 copyWord).flatten

theorem point_move (s : Cpu) (live : s.ms = none) (b : Buffers (s.regs.get .r15+56#64) (s.regs.get .rsp + 144#64) 12) :
    let t := execute pointMove s
    Steady s t ∧ byteView t.mem = copyWords (byteView s.mem) (s.regs.get .r15+56#64) (s.regs.get .rsp + 144#64) 12 ∧
      t.rip = s.rip+180#64 ∧ t.regs.get .r8 = s.regs.get .r8 := by
  rw [pointMove,execute_append]
  let u := execute pointHead s
  obtain ⟨h,m,pc,source,target,status⟩ := point_head s live
  have z : Buffers (dst u) (src u) 12 := by rw [target,source]; exact b
  have ok : u.ms = none := h.live.trans live
  have k := copy_prefix u ok z.target z.source (.inr z.apart) 12 (by decide)
  refine ⟨h.trans (k.steady ok),?_,?_,k.keepr8.trans status⟩
  · rw [k.memory,m,target,source]
  · rw [k.pc,pc,BitVec.add_assoc]
    rfl

#print axioms point_move

end Crypto.BlsFastAggregateVerifyCached.X86_64.Publish
