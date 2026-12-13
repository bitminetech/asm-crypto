import Proofs.HMACSHA256.X86FinishProfileResources

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference FinishProfile
open KeyProfile (System)
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (memoryBytes32)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure ProfileFinishResult (s out : Cpu) (inner : ByteList) (key : HmacKeyBlock) : Prop where
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  digest : memoryBytes32 (byteView out.mem) (s.regs.get .rdx) = (hmacFinish inner key).map UInt8.toBitVec

theorem profile_finish_return (fast : Bool) (os : System) (base : Val) (s : Cpu)
    (inner : ByteList) (key : HmacKeyBlock) (extent : Nat) (authority : Authority)
    (caller : ProfileFinishCaller fast os base s inner key extent authority) :
    ∃ after out, ∃ body : ProfileFinishBody fast os base (enteredFrame .finish s) after inner key extent authority,
      (x86Finish os fast).Loaded base body.afterInner.mem.read ∧
      (x86Finish os fast).Loaded base after.mem.read ∧ canonical (after.mem.readSize .q (after.regs.get .rsp + 184#64)) = true ∧ runRange finish 0xaf 8 after = some out ∧ ProfileFinishResult s out inner key ∧
      ∀ p, ¬ (profileFinishWorkspace fast s).Contains p → ¬ (finishMac s).Contains p →
        out.mem.read p = s.mem.read p := by
  obtain ⟨after, body, midLoaded, doneLoaded, frame, ret, slots⟩ := profile_finish_ready fast os base s inner key extent authority caller
  let out := restoredState after 136#64 7
  have target : canonical (after.mem.readSize .q (after.regs.get .rsp + 184#64)) = true := by
    rw [ret]
    exact caller.returnCanonical
  have exit := (returns after body.outerResult.live).2.2 target
  obtain ⟨rsp, rip, mem⟩ := restored_stack_and_link after 136#64 7
  refine ⟨after, out, body, midLoaded, doneLoaded, target, exit, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (show out.rip = after.mem.readSize .q (after.regs.get .rsp + 184#64) by
      simpa only [BitVec.add_assoc] using rip).trans ret
  · change (restoredState after 136#64 7).regs.get .rsp = _
    rw [rsp, BitVec.add_assoc, body.sp, entered_frame_stack, HmacRoutine.locals, BitVec.sub_sub]
    calc
      _ = (s.regs.get .rsp - 184#64) + (184#64 + 8#64) := rfl
      _ = s.regs.get .rsp + 8#64 := by rw [← BitVec.add_assoc, BitVec.sub_add_cancel]
  · exact (restored_live after 136#64 7).trans body.outerResult.live
  · exact (restored_status after 136#64 7).trans body.outerResult.status
  · intro i
    exact (restored_register after 136#64 7 i).trans (slots i)
  · change memoryBytes32 (byteView (restoredState after 136#64 7).mem) (s.regs.get .rdx) = _
    rw [mem, ← entered_frame_register .finish s .rdx (by decide)]
    exact body.digest
  · intro p offStack offMac
    change (restoredState after 136#64 7).mem.read p = _
    rw [mem, frame p offStack offMac]

end Crypto.HMACSHA256.X86_64
