import Proofs.X25519.X86Calls
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState pushedMemory)

def saveFrame := callerEnter 520#64 7

def restoreFrame := returnCode 520#64 7

set_option maxRecDepth 16384 in
theorem frame_bytes :
    (instructions.take 7).mapM decodeChunk = some saveFrame ∧
    (instructions.drop 199).mapM decodeChunk = some restoreFrame := by
  decide +kernel

theorem entry_frame (s : Cpu) (live : s.ms = none) :
    let out := execute saveFrame s
    out.regs = s.regs.set .rsp (s.regs.get .rsp - 568#64) ∧ out.mem = pushedMemory s 6 ∧
      out.rip = s.rip + 17#64 ∧ out.ms = none := by
  rw [saveFrame, caller_enter_execution _ _ _ live]
  obtain ⟨status, pc, regs, mem⟩ := entered_caller_state s 520#64 7
  refine ⟨?_, mem, pc, status.trans live⟩
  rw [regs, Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub]
  rfl

theorem return_frame (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 568#64)) = true) :
    execute restoreFrame s = restoredState s 520#64 7 := by
  apply caller_leave_execution s 520#64 7 live
  rw [BitVec.add_assoc]
  exact target

end Crypto.X25519.Ladder.X86_64
