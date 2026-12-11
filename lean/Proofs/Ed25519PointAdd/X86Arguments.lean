import Proofs.Ed25519PointAdd.X86Code
import Proofs.Ed25519PointEncode.X86PowerArguments

namespace Crypto.Ed25519.PointAdd.X86_64

open X86
open Crypto.Ed25519.PointEncode.X86_64 (encoderLea encoderMov argumentAddress argumentMove)

def slotAddress (base : Val) (s : Cpu) : Slot → Val
  | .coefficient => base + BitVec.ofNat 64 coefficientOffset
  | .local off => s.regs.get .rsp + BitVec.ofNat 64 off
  | .output off => s.regs.get .rbx + BitVec.ofNat 64 off

structure Arguments (base : Val) (i : Cursor) (s t : Cpu) : Prop where
  left : t.regs.get .rdi = slotAddress base s (stage i).left
  right : t.regs.get .rsi = slotAddress base s (stage i).right
  destination : t.regs.get .rdx = slotAddress base s (stage i).dst
  stack : t.regs.get .rsp = s.regs.get .rsp
  out : t.regs.get .rbx = s.regs.get .rbx
  pc : t.rip = s.rip + BitVec.ofNat 64 (((argumentCode i).map Instr.len).sum)
  live : t.ms = none
  memory : t.mem = s.mem

def setupValue (s : Cpu) : Slot → Val
  | .coefficient => s.rip + 7#64 + 0xcce#64
  | .local off => s.regs.get .rsp + BitVec.ofNat 64 off
  | .output off => s.regs.get .rbx + BitVec.ofNat 64 off

theorem setupEffect (s : Cpu) (slot : Slot) (dst : GPR) (live : s.ms = none) :
    step (setup slot dst) s = {s with
      regs := s.regs.set dst (setupValue s slot)
      rip := s.rip + BitVec.ofNat 64 (setup slot dst).len} := by
  cases slot with
  | «local» off =>
    exact argumentAddress s dst .rsp off _ live
  | output off =>
    cases off with
    | zero => simpa [setup, setupValue, encoderMov] using argumentMove s dst .rbx live
    | succ off => exact argumentAddress s dst .rbx (off + 1) 4 live
  | coefficient =>
    unfold setup
    rw [step_lea _ _ _ live rfl]
    simp [Ea.offset, Value.writeView_q, setupValue]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem arguments {base : Val} (i : Cursor) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (callStart i)) (live : s.ms = none) :
    Arguments base i s (run (argumentCode i) s) := by
  fin_cases i <;> constructor <;>
    simp (config := {decide := true}) [argumentCode, stage, stages, run, setupEffect, setupValue,
      slotAddress, Regs.get_set_same, Regs.get_set_ne, BitVec.ofNat_add, BitVec.add_assoc, live]
  all_goals try rfl
  rw [pc]
  change base + 539#64 + (8#64 + (8#64 + 3285#64)) = base + 3840#64
  bv_omega

end Crypto.Ed25519.PointAdd.X86_64
