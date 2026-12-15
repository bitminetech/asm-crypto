import Proofs.BlsKeyCacheFill.X86Keep
import Proofs.BlsKeyCacheFill.Buffers

namespace Crypto.BlsKeyCacheFill.X86_64

open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
set_option maxRecDepth 21000
set_option maxHeartbeats 2600000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)

theorem Copied.steady {s t : Cpu} {n : Nat} (c : Copied s t n) (live : s.ms = none) : Steady s t :=
  ⟨c.stack,c.dstSaved,c.srcSaved,c.keepr13,c.keepr12,c.keepr14,c.keepr15,c.live.trans live.symm⟩

def keyMove := keyHead ++ (List.replicate 6 copyWord).flatten

theorem key_move (s : Cpu) (live : s.ms = none) (b : Buffers (s.regs.get .r15+8#64) (s.regs.get .r14) 6) :
    let t := execute keyMove s
    Steady s t ∧ byteView t.mem = copyWords (byteView s.mem) (s.regs.get .r15+8#64) (s.regs.get .r14) 6 ∧
      t.rip = s.rip+94#64 ∧ t.regs.get .r8 = s.regs.get .rax := by
  rw [keyMove,execute_append]
  let u := execute keyHead s
  obtain ⟨h,m,pc,source,target,status⟩ := key_head s live
  have z : Buffers (dst u) (src u) 6 := by rw [target,source]; exact b
  have ok : u.ms = none := h.live.trans live
  have k := copy_prefix u ok z.target z.source (.inr z.apart) 6 (by decide)
  refine ⟨h.trans (k.steady ok),?_,?_,k.keepr8.trans status⟩
  · rw [k.memory,m,target,source]
  · rw [k.pc,pc,BitVec.add_assoc]
    rfl

def pointMove := pointHead ++ (List.replicate 12 copyWord).flatten

theorem point_move (s : Cpu) (live : s.ms = none) (b : Buffers (s.regs.get .r15+56#64) (s.regs.get .rsp) 12) :
    let t := execute pointMove s
    Steady s t ∧ byteView t.mem = copyWords (byteView s.mem) (s.regs.get .r15+56#64) (s.regs.get .rsp) 12 ∧
      t.rip = s.rip+176#64 ∧ t.regs.get .r8 = s.regs.get .r8 := by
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

end Crypto.BlsKeyCacheFill.X86_64
