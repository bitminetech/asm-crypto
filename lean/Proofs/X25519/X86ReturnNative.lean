import Proofs.X25519.X86Frame
import Proofs.X25519.X86Outcome
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg platformState)
open Crypto.HMACSHA256.X86_64
  (restoredState restored_register restored_stack_and_link restored_status restored_live restored_direction
   pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory readyReturn returnSlots restoreSlot releaseFrame)

def restored (s : Cpu) := execute restoreFrame s

structure ReturnEffect (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp + 576#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp + 568#64)
  saved : ∀ j : Fin 6, out.regs.get (savedReg j) =
    s.mem.readSize .q (s.regs.get .rsp + 520#64 + BitVec.ofNat 64 (savedOffset j))
  status : out.regs.get .rax = s.regs.get .rax
  mem : out.mem = s.mem
  platform : platformState out = platformState s
  live : out.ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem restored_platform (s : Cpu) (frame : Val) (len : Nat) :
    platformState (restoredState s frame len) = platformState s := by
  simp only [platformState, restoredState, readyReturn, returnSlots, List.foldl_cons, List.foldl_nil,
    restoreSlot, releaseFrame, Flags.add, Flags.fromResult]

theorem restore_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 568#64)) = true) :
    ReturnEffect s (restored s) := by
  unfold restored
  rw [return_frame s live target]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link s 520#64 7
  refine ⟨?_, ?_, restored_register s 520#64 7, restored_status _ _ _, memory, restored_platform _ _ _,
    (restored_live _ _ _).trans live⟩
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using sp
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using pc

theorem saved_frame_word (s : Cpu) (live : s.ms = none) (j : Fin 6) :
    (execute saveFrame s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset j)) =
      s.regs.get (savedReg j) := by
  have slot := frame_saved_word .entry s j
  rw [frame_saved_memory] at slot
  rw [(entry_frame s live).2.1]
  exact slot

theorem restore_registers (original epilogue : Cpu) (live : epilogue.ms = none)
    (stack : epilogue.regs.get .rsp = original.regs.get .rsp - 568#64)
    (preserved : ∀ j : Fin 6,
      epilogue.mem.readSize .q (savedBase original + BitVec.ofNat 64 (savedOffset j)) =
        original.regs.get (savedReg j))
    (link : epilogue.mem.readSize .q (original.regs.get .rsp) = original.mem.readSize .q (original.regs.get .rsp))
    (target : canonical (original.mem.readSize .q (original.regs.get .rsp)) = true) :
    let out := restored epilogue
    out.regs.get .rsp = original.regs.get .rsp + 8#64 ∧ out.rip = original.mem.readSize .q (original.regs.get .rsp) ∧
      (∀ j : Fin 6, out.regs.get (savedReg j) = original.regs.get (savedReg j)) ∧
      out.regs.get .rax = epilogue.regs.get .rax ∧ out.mem = epilogue.mem ∧
      platformState out = platformState epilogue ∧ out.ms = none := by
  have toReturn : epilogue.regs.get .rsp + 568#64 = original.regs.get .rsp := by
    rw [stack, BitVec.sub_add_cancel]
  have effect := restore_effect epilogue live (by rwa [toReturn, link])
  refine ⟨?_, ?_, ?_, effect.status, effect.mem, effect.platform, effect.live⟩
  · rw [effect.stack, ← show 568#64 + 8#64 = 576#64 from rfl, ← BitVec.add_assoc, toReturn]
  · rw [effect.link, toReturn, link]
  · intro j
    have saveAddress : epilogue.regs.get .rsp + 520#64 = savedBase original := by
      rw [stack, savedBase, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [effect.saved, saveAddress]
    exact preserved j

end Crypto.X25519.Ladder.X86_64
