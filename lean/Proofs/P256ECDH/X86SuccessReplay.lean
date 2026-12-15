import Proofs.P256ECDH.X86SerializeReplay

namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.P256.PointMul.X86_64 (restoreCode)
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

theorem success_finish_replay {base : Val} {a : Authority} {s t out : Cpu} {q : PointMul.Point}
    {events : List Crypto.X86_64.Event} [Prefix s] (c : Entry base a s) (place : Placement base a s)
    (yes : valid (inputValue s) = true) (mul : PointMul.X86_64.Result (mulEntered s) t q)
    (inv : PointAffine.X86_64.Invocation (affineBase base) a (affineEntered t))
    (affine : PointAffine.X86_64.Result (affineEntered t) out inv.inputPoint)
    (path : LinkedReplay (family base) a s events out) :
    LinkedReplay (family base) a out
      (parentTrace serializeCode out ++ parentTrace restoreCode (serialized out)) (successReturned out) ∧
    SuccessReturn s (successReturned out) ∧
    ∀ i : Fin 32, (successReturned out).mem.read (s.regs.get .rdx + BitVec.ofNat 64 i.val) =
      ((EthLib.Base.ByteOrder.toBE 32 (PointAffine.reference ⟨q.x, q.y, q.z⟩).1).get i).toBitVec := by
  obtain ⟨pc, sp, live, ptr, _, _⟩ := affine_ready c place yes mul inv affine
  have serial := serializer_replay c place yes mul inv affine path
  have full := path.append serial
  have rights := c.executable .main
  have loaded := full.keeps_code ⟨rights.code, rights.separate⟩ (c.code .main)
  have state := serialized_state out live
  have endPC : (serialized out).rip = base + 282#64 := by
    rw [state.2.2.2.2.1, pc]
    change base + 205#64 + 77#64 = _
    bv_omega
  have endSP : (serialized out).regs.get .rsp = s.regs.get .rsp - 344#64 := state.2.1.trans sp
  have done := success_returns c place yes mul inv affine
  have checked : checkFragment 282 restoreCode = true := by decide +kernel
  have ending := fragment_replay checked endPC loaded rights (restore_grants c.toInitial state.2.2.2.2.2 endSP) done.live
  refine ⟨serial.append ending, done, ?_⟩
  intro i
  have held (p : Val) (inside : (returnSlot s).Contains p) :
      (Crypto.X86_64.byteView (serialized out).mem).cells p = (Crypto.X86_64.byteView s.mem).cells p := by
    have o : ¬(output s).Contains p := fun hit => c.outputReturn p ⟨hit, inside⟩
    have f : ¬(frame s).Contains p := fun hit => c.frameReturn p ⟨hit, inside⟩
    have keep : (serialized out).mem.read p = out.mem.read p := by
      rw [state.2.2.2.1]
      exact emitted_outside c live ptr p o
    exact Crypto.P256.PointLoad.X86_64.view_cells _ _ p
      (keep.trans (affine_return_outside c place yes mul inv affine p f))
  have link := Crypto.P256.PointLoad.read_word_on c.returnRead.valid held 0 (by change 8 ≤ 8; decide)
  change (Crypto.X86_64.byteView (serialized out).mem).read64 (s.regs.get .rsp + 0#64) =
    (Crypto.X86_64.byteView s.mem).read64 (s.regs.get .rsp + 0#64) at link
  simp only [BitVec.add_zero, ← Crypto.X86_64.byteView_read64] at link
  have retAt : (serialized out).regs.get .rsp + 296#64 + 48#64 = s.regs.get .rsp := by rw [endSP]; bv_omega
  have retCanon : canonical ((serialized out).mem.readSize .q ((serialized out).regs.get .rsp + 296#64 + 48#64)) = true := by
    rw [retAt, link]
    exact c.returnCanonical

  have effect := caller_leave_execution (serialized out) 296#64 7 state.2.2.2.2.2 retCanon
  obtain ⟨_, _, memory⟩ := restored_stack_and_link (serialized out) 296#64 7
  rw [show successReturned out = restoredState (serialized out) 296#64 7 from effect, memory]
  exact encoded_output c place yes mul inv affine i

end Crypto.P256.ECDH.X86_64
