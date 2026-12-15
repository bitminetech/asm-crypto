import Proofs.P256ECDH.X86AffineRun
import Proofs.P256ECDH.X86AffineSpills
import Proofs.P256ECDH.X86AffineOutside
import Proofs.P256ECDH.X86AffineReady
import Proofs.P256ECDH.X86SerializeFinish

namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.P256.PointMul.X86_64 (restoreCode)
open Crypto.P256.PointLoad (read_word_on)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link restored_register
  restored_status restored_live frame_saved_word frame_saved_memory)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

def successReturned (t : Cpu) := execute restoreCode (serialized t)

structure SuccessReturn (s t : Cpu) : Prop where
  status : t.regs.get .rax = 0#64
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  outside : ∀ p, ¬(frame s).Contains p → ¬(output s).Contains p → t.mem.read p = s.mem.read p
  live : t.ms = none

theorem success_returns {base : Val} {a : Authority} {s t out : Cpu} {q : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (mul : PointMul.X86_64.Result (mulEntered s) t q)
    (inv : PointAffine.X86_64.Invocation (affineBase base) a (affineEntered t))
    (affine : PointAffine.X86_64.Result (affineEntered t) out inv.inputPoint) :
    SuccessReturn s (successReturned out) := by
  obtain ⟨_, stack, live, pointer, _, _⟩ := affine_ready c place yes mul inv affine
  obtain ⟨status, serializeStack, _, serializeMemory, _, serializeLive⟩ := serialized_state out live
  have sp : (serialized out).regs.get .rsp = s.regs.get .rsp - 344#64 := serializeStack.trans stack
  have serializeOutside (p : Val) (away : ¬(output s).Contains p) :
      (serialized out).mem.read p = out.mem.read p := by
    rw [serializeMemory]
    exact emitted_outside c live pointer p away
  have held p (inside : (returnSlot s).Contains p) :
      (byteView (serialized out).mem).cells p = (byteView s.mem).cells p := by
    have o : ¬(output s).Contains p := fun hit => c.outputReturn p ⟨hit, inside⟩
    have f : ¬(frame s).Contains p := fun hit => c.frameReturn p ⟨hit, inside⟩
    have eq := (serializeOutside p o).trans (affine_return_outside c place yes mul inv affine p f)
    exact Crypto.P256.PointLoad.X86_64.view_cells _ _ p eq
  have link := read_word_on c.returnRead.valid held 0 (by change 8 ≤ 8; decide)
  change (byteView (serialized out).mem).read64 (s.regs.get .rsp + 0#64) =
    (byteView s.mem).read64 (s.regs.get .rsp + 0#64) at link
  simp only [BitVec.add_zero, ← byteView_read64] at link
  have returnedAt : (serialized out).regs.get .rsp + 296#64 + 48#64 = s.regs.get .rsp := by rw [sp]; bv_omega
  have frameAt : (serialized out).regs.get .rsp + 296#64 = (spills s).base := by rw [sp, spills_base]; bv_omega
  have destination : canonical ((serialized out).mem.readSize .q ((serialized out).regs.get .rsp + 296#64 + 48#64)) = true := by
    rw [returnedAt, link]
    exact c.returnCanonical
  have effect : successReturned out = restoredState (serialized out) 296#64 7 :=
    caller_leave_execution (serialized out) 296#64 7 serializeLive destination
  obtain ⟨rsp, pc, memory⟩ := restored_stack_and_link (serialized out) 296#64 7
  have spillsHeld (p : Val) (inside : (spills s).Contains p) :
      (byteView (serialized out).mem).cells p = (byteView (framed s).mem).cells p := by
    have f := regionSlice_inside (frame s) 1216 48 c.stackRead.valid (by change 1264 ≤ 1264; decide) p inside
    have o : ¬(output s).Contains p := fun hit => c.frameOutput p ⟨f, hit⟩
    exact (Crypto.P256.PointLoad.X86_64.view_cells _ _ p (serializeOutside p o)).trans
      (affine_return_spills c place yes mul inv affine p inside)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [effect, restored_status]; exact status
  · rw [effect, pc, returnedAt, link]
  · rw [effect, rsp, sp]; bv_omega
  · intro i
    rw [effect, restored_register, frameAt]
    have words := read_word_on (regionSlice_valid (frame s) 1216 48 c.stackRead.valid (by change 1264 ≤ 1264; decide))
      spillsHeld (8 * (5 - i.val)) (by change 8 * (5 - i.val) + 8 ≤ 48; have := i.isLt; omega)
    simp only [← byteView_read64] at words
    change (serialized out).mem.readSize .q ((spills s).base + BitVec.ofNat 64 (8 * (5 - i.val))) =
      (framed s).mem.readSize .q ((spills s).base + BitVec.ofNat 64 (8 * (5 - i.val))) at words
    rw [words, (framed_effect s c.live).memory, ← frame_saved_memory .entry s, spills_base]
    exact frame_saved_word .entry s i
  · intro p f o
    rw [effect, memory]
    exact (serializeOutside p o).trans (affine_return_outside c place yes mul inv affine p f)
  · rw [effect, restored_live]; exact serializeLive

end Crypto.P256.ECDH.X86_64
