import Proofs.Secp256k1ECDH.X86Prefix
import Proofs.Secp256k1Verify.Spills
import Proofs.Secp256k1Verify.X86Entry

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (caller_leave_execution execute_append)
open Crypto.P256.PointLoad (read_word_on)
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link restored_register
  restored_status restored_live frame_saved_word frame_saved_memory)
open Crypto.X86_64.Linked (LinkedReplay)
open ECDH.X86_64 (parentTrace trace_append)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

structure Restored (s u t : Cpu) : Prop where
  status : t.regs.get .rax = u.regs.get .rax
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  memory : t.mem = u.mem
  live : t.ms = none

attribute [local irreducible] runOps parentTrace framed

theorem restore_effect {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 888#64) (live : u.ms = none)
    {dst : Val} (kept : Spills (byteView (framed s).mem) (byteView u.mem) (spills s).base dst 56) :
    Restored s u (runOps restoreCode u) := by
  have returnedAt : u.regs.get .rsp + 840#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have frameAt : u.regs.get .rsp + 840#64 = (spills s).base := by
    rw [stack, spills_base]
    bv_omega
  have held q (inside : (returnSlot s).Contains q) :
      (byteView (framed s).mem).cells q = (byteView s.mem).cells q :=
    by simp only [byteView, Arm64.Memory.ofFn, framed_outside c q (fun near => c.frameReturn q ⟨near, inside⟩)]
  have link := read_word_on c.returnRead.valid held 0 (by change 8 ≤ 8; decide)
  change (byteView (framed s).mem).read64 (s.regs.get .rsp + 0#64) =
    (byteView s.mem).read64 (s.regs.get .rsp + 0#64) at link
  simp only [BitVec.add_zero, ← byteView_read64] at link
  have original : u.mem.readSize .q (s.regs.get .rsp) = (framed s).mem.readSize .q (s.regs.get .rsp) := by
    have preserved := kept.read 48 (by decide)
    rw [spills_base,show BitVec.ofNat 64 48 = 48#64 from rfl,BitVec.sub_add_cancel,
      ← byteView_read64,← byteView_read64] at preserved
    exact preserved
  have destination : canonical (u.mem.readSize .q (u.regs.get .rsp + 840#64 + 48#64)) = true := by
    rw [returnedAt,original,link]
    exact c.returnCanonical
  have effect : runOps restoreCode u = restoredState u 840#64 7 :=
    caller_leave_execution u 840#64 7 live destination
  obtain ⟨sp, pc, restoredMem⟩ := restored_stack_and_link u 840#64 7
  constructor
  · rw [effect, restored_status]
  · rw [effect, pc, returnedAt,original,link]
  · rw [effect, sp, stack]; bv_omega
  · intro i
    have preserved := kept.read (8 * (5 - i.val)) (by omega)
    rw [← byteView_read64,← byteView_read64] at preserved
    rw [effect, restored_register, frameAt,preserved,spills_base,(framed_effect s c.live).memory,
      ← frame_saved_memory .entry s]
    exact frame_saved_word .entry s i
  · rw [effect,restoredMem]
  · rw [effect,restored_live]; exact live
end Crypto.Secp256k1.Verify.X86_64
