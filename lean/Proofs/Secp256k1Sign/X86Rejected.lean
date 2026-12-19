import Proofs.Secp256k1Sign.X86Entry

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.P256.PointLoad (read_word_on read_limbs_on)
open Crypto.HMACSHA256.X86_64 (savedOffset restoredState restored_stack_and_link restored_register
  restored_status restored_live frame_saved_word frame_saved_memory)

set_option maxRecDepth 19000
set_option maxHeartbeats 1500000


attribute [local irreducible] execute framed tested

structure Rejected (s t : Cpu) : Prop where
  status : t.regs.get .rax = 4#64
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  outside : ∀ q, ¬(frame s).Contains q → t.mem.read q = s.mem.read q
  live : t.ms = none


private theorem close_frame {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s)
    (g : Decision base s u) : Rejected s (execute restoreCode u) := by
  have stack := g.stack
  have mem := g.memory
  have returnedAt : u.regs.get .rsp + 1016#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have frameAt : u.regs.get .rsp + 1016#64 = (spills s).base := by
    rw [stack, spills_base]
    bv_omega
  have held q (inside : (returnSlot s).Contains q) :
      (byteView (framed s).mem).cells q = (byteView s.mem).cells q :=
    by simp only [byteView, Arm64.Memory.ofFn, framed_outside c q (fun near => c.frameReturn q ⟨near, inside⟩)]
  have link := read_word_on c.returnRead.valid held 0 (by change 8 ≤ 8; decide)
  change (byteView (framed s).mem).read64 (s.regs.get .rsp + 0#64) =
    (byteView s.mem).read64 (s.regs.get .rsp + 0#64) at link
  simp only [BitVec.add_zero, ← byteView_read64] at link
  have destination : canonical (u.mem.readSize .q (u.regs.get .rsp + 1016#64 + 48#64)) = true := by
    rw [returnedAt, mem, link]
    exact c.returnCanonical
  have effect : execute restoreCode u = restoredState u 1016#64 7 :=
    caller_leave_execution u 1016#64 7 g.live destination
  obtain ⟨sp, pc, restoredMem⟩ := restored_stack_and_link u 1016#64 7
  constructor
  · rw [effect, restored_status]
    exact g.status
  · rw [effect, pc, returnedAt, mem, link]
  · rw [effect, sp, stack]
    bv_omega
  · intro i
    rw [effect, restored_register, frameAt, mem, spills_base, (framed_effect s c.live).memory,
      ← frame_saved_memory .entry s]
    exact frame_saved_word .entry s i
  · intro q away
    rw [effect, restoredMem, mem]
    exact framed_outside c q away
  · rw [effect, restored_live]
    exact g.live

theorem rejected_returns {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s)
    (bad : valid (inputValue s) = false) : (tested s).rip = base + 0x8bb#64 ∧ Rejected s (rejected s) := by
  have g := decision c
  refine ⟨?_, close_frame c g⟩
  rw [g.pc, bad]
  rfl

end Crypto.Secp256k1.Sign.X86_64
