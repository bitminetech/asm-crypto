import Proofs.AES128GCMAE.X86Entry

namespace Crypto.AES128GCMAE.X86_64

open X86
open Crypto.AES128CTR.X86_64 (encrypt4_pushes_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerStack caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (returnCode pushedMemory savedBase savedOffset frame_saved_memory frame_saved_word
  restored_register restored_live restored_status restored_stack_and_link)
open Crypto.X86_64 (savedReg)
open Crypto.ARM64.Imported (address_delta)

def wrapperReturn (s : Cpu) : Cpu := execute (returnCode 824#64 7) s
def executeReject (s : Cpu) : Cpu := wrapperReturn (wrapperGuard s)

theorem wrapper_saved_base (s : Cpu) : savedBase s = wrapperStack s + 824#64 := by
  unfold wrapperStack callerStack
  rw [BitVec.sub_add_cancel]
  rfl

structure WrapperReturnResult (s ready out : Cpu) : Prop where
  status : out.regs.get .rax = ready.regs.get .rax
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  memory : out.mem = ready.mem
  live : out.ms = none

set_option maxRecDepth 8192 in
theorem wrapper_return_effect (s ready : Cpu) (live : ready.ms = none)
    (stack : ready.regs.get .rsp = wrapperStack s) (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (frame : ∀ (i : Fin 7) (j : Fin 8),
      let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      ready.mem.read p = (pushedMemory s 6).read p) :
    WrapperReturnResult s ready (wrapperReturn ready) := by
  have saved (i : Fin 7) : ready.mem.readSize .q (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (8 * i.val)) := by
    apply Mem.readN_congr _ _ _ 8
    intro j width
    exact frame i ⟨j,width⟩
  have popBase : ready.regs.get .rsp + 824#64 = savedBase s := by rw [stack, wrapper_saved_base]
  have atLink : savedBase s + 48#64 = s.regs.get .rsp := BitVec.sub_add_cancel _ _
  have originalLink : ready.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [← atLink, show ready.mem.readSize .q (savedBase s + 48#64) = _ from saved 6]
    apply Mem.readN_congr _ _ _ 8
    intro j width
    apply encrypt4_pushes_outside
    change 48 ≤ (savedBase s + BitVec.ofNat 64 48 + BitVec.ofNat 64 j - savedBase s).toNat
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64)]
    omega
  have cursor : ready.regs.get .rsp + 824#64 + 48#64 = s.regs.get .rsp := by rw [popBase, atLink]
  have target : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 824#64 + 48#64)) = true := by
    rwa [cursor, originalLink]
  unfold wrapperReturn
  rw [caller_leave_execution ready 824#64 7 live target]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link ready 824#64 7
  refine ⟨restored_status .., ?_, ?_, ?_, memory, (restored_live ..).trans live⟩
  · rw [sp, show 56#64 = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, cursor]
  · rw [pc, cursor, originalLink]
  · intro i
    rw [restored_register, popBase]
    have word : ready.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) :=
      saved ⟨5 - i.val, by omega⟩
    change ready.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = _
    rw [word, ← frame_saved_memory .entry s]
    exact frame_saved_word .entry s i

theorem wrapper_reject_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (fields : WrapperHeaderRead s) (exit : canonical (wrapperPC base 0x202) = true)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (short : (wrapperOutputCapacity s).toNat < 40 + (wrapperInputCount s).toNat) :
    let out := executeReject s
    out.regs.get .rax = 1#64 ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
    (wrapperGuard s).rip = wrapperPC base 0x202 ∧
    (∀ p, 48 ≤ (p - savedBase s).toNat → out.mem.read p = s.mem.read p) := by
  let ready := wrapperGuard s
  obtain ⟨guard, branch⟩ := wrapper_guard_effect base s live pc fields exit
  have rejected : ready.rip = wrapperPC base 0x202 := by rw [show ready.rip = _ from branch, if_pos short]
  have effect := wrapper_return_effect s ready guard.live guard.stack link (fun _ _ => by rw [guard.memory])
  refine ⟨effect.status.trans guard.status, effect.stack, effect.link, effect.live, effect.registers, rejected, ?_⟩
  intro p away
  change (wrapperReturn ready).mem.read p = _
  rw [effect.memory, guard.memory]
  exact encrypt4_pushes_outside s p away

end Crypto.AES128GCMAE.X86_64
