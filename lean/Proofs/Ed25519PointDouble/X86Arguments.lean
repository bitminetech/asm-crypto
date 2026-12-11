import Proofs.Ed25519PointDouble.X86Code
import Proofs.Ed25519PointEncode.X86PowerArguments

namespace Crypto.Ed25519.PointDouble.X86_64

open X86
open Crypto.Ed25519.PointEncode.X86_64 (encoderLea encoderMov argumentAddress argumentMove)

def slotAddress (s : Cpu) : Slot → Val
  | .local off => s.regs.get .rsp + BitVec.ofNat 64 off
  | .output off => s.regs.get .rbx + BitVec.ofNat 64 off

structure Arguments (i : Cursor) (s t : Cpu) : Prop where
  left : t.regs.get .rdi = slotAddress s (stage i).left
  right : t.regs.get .rsi = slotAddress s (stage i).right
  destination : t.regs.get .rdx = slotAddress s (stage i).dst
  stack : t.regs.get .rsp = s.regs.get .rsp
  out : t.regs.get .rbx = s.regs.get .rbx
  pc : t.rip = s.rip + BitVec.ofNat 64 (((argumentCode i).map Instr.len).sum)
  live : t.ms = none
  memory : t.mem = s.mem

theorem setupEffect (s : Cpu) (slot : Slot) (dst : GPR) (live : s.ms = none) :
    step (setup slot dst) s = {s with
      regs := s.regs.set dst (slotAddress s slot)
      rip := s.rip + BitVec.ofNat 64 (setup slot dst).len} := by
  cases slot with
  | «local» off =>
    exact argumentAddress s dst .rsp off _ live
  | output off =>
    cases off with
    | zero => simpa [setup, slotAddress, encoderMov] using argumentMove s dst .rbx live
    | succ off => exact argumentAddress s dst .rbx (off + 1) 4 live

theorem slotAddress_set (s : Cpu) (slot : Slot) (r : GPR) (value : Val) (rip : Val)
    (sp : r ≠ .rsp) (out : r ≠ .rbx) :
    slotAddress {s with regs := s.regs.set r value, rip := rip} slot = slotAddress s slot := by
  cases slot <;> simp [slotAddress, Regs.get_set_ne, sp, out, Ne.symm sp, Ne.symm out]

set_option maxRecDepth 10000 in
theorem arguments (i : Cursor) (s : Cpu) (live : s.ms = none) :
    Arguments i s (run (argumentCode i) s) := by
  by_cases order : i.val < 10
  · simp only [argumentCode, if_pos order, run, List.foldl_cons, List.foldl_nil]
    constructor <;> simp (config := {decide := true}) [setupEffect, Regs.get_set_same, Regs.get_set_ne, slotAddress, argumentCode, order, BitVec.ofNat_add, BitVec.add_assoc, live] <;> split <;> simp (config := {decide := true}) [Regs.get_set_ne]
  · simp only [argumentCode, if_neg order, run, List.foldl_cons, List.foldl_nil]
    constructor <;> simp (config := {decide := true}) [setupEffect, Regs.get_set_same, Regs.get_set_ne, slotAddress, argumentCode, order, BitVec.ofNat_add, BitVec.add_assoc, live] <;> split <;> simp (config := {decide := true}) [Regs.get_set_ne]

end Crypto.Ed25519.PointDouble.X86_64
