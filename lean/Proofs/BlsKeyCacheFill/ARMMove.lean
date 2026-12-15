import Proofs.BlsKeyCacheFill.ARMKeep
import Proofs.BlsKeyCacheFill.Buffers

namespace Crypto.BlsKeyCacheFill.ARM64

open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
set_option maxRecDepth 21000
set_option maxHeartbeats 2600000

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)

theorem Copied.steady {s t : State} {n : Nat} (c : Copied s t n) : Steady s t :=
  ⟨c.stack,c.dstSaved,c.srcSaved,c.keepx21,c.keepx22,c.keepx23,c.keepx24,c.live⟩

def keyMove := keyHead ++ (List.replicate 3 copyPair).flatten

theorem key_move (s : State) (b : Buffers (s.readReg64 .x24+8#64) (s.readReg64 .x23) 6)
    (a : CopyAccess s.mem (s.readReg64 .x24+8#64) (s.readReg64 .x23) 6) :
    let t := runDecoded keyMove s
    Steady s t ∧ t.mem = copyWords s.mem (s.readReg64 .x24+8#64) (s.readReg64 .x23) 6 ∧ t.pc = s.pc+32#64 := by
  rw [keyMove,run_append]
  let u := runDecoded keyHead s
  obtain ⟨h,m,pc,source,target⟩ := key_head s
  have z : Buffers (pairTarget u) (pairSource u) 6 := by rw [target,source]; exact b
  have w : CopyAccess u.mem (pairTarget u) (pairSource u) 6 := by rw [target,source,m]; exact a
  have k := copy_prefix u z.target z.source (.inr z.apart) w.read w.write 3 (by decide)
  refine ⟨h.trans k.steady,?_,?_⟩
  · rw [k.memory,m,target,source]
  · rw [k.pc,pc,BitVec.add_assoc]
    rfl

def pointMove := pointHead ++ (List.replicate 6 copyPair).flatten

theorem point_move (s : State) (b : Buffers (s.readReg64 .x24+56#64) (s.sp) 12)
    (a : CopyAccess s.mem (s.readReg64 .x24+56#64) (s.sp) 12) :
    let t := runDecoded pointMove s
    Steady s t ∧ t.mem = copyWords s.mem (s.readReg64 .x24+56#64) (s.sp) 12 ∧ t.pc = s.pc+56#64 := by
  rw [pointMove,run_append]
  let u := runDecoded pointHead s
  obtain ⟨h,m,pc,source,target⟩ := point_head s
  have z : Buffers (pairTarget u) (pairSource u) 12 := by rw [target,source]; exact b
  have w : CopyAccess u.mem (pairTarget u) (pairSource u) 12 := by rw [target,source,m]; exact a
  have k := copy_prefix u z.target z.source (.inr z.apart) w.read w.write 6 (by decide)
  refine ⟨h.trans k.steady,?_,?_⟩
  · rw [k.memory,m,target,source]
  · rw [k.pc,pc,BitVec.add_assoc]
    rfl

end Crypto.BlsKeyCacheFill.ARM64
