import Proofs.Secp256k1PointAdd.X86Frame
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Secp256k1.PointAdd.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (moveArgument)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution execute_append)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def openFrame (s : Cpu) : Cpu := execute (enter ++ setup) s

structure Opened (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 34#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 504#64
  output : t.regs.get .rbx = s.regs.get .rdx
  input : t.regs.get .rdi = s.regs.get .rdi
  second : t.regs.get .rsi = s.regs.get .rsi
  pool : t.regs.get .r15 = s.rip + 0xf08#64
  coefficient : t.regs.get .r14 = s.rip + 0x1018#64
  memory : t.mem = Crypto.HMACSHA256.X86_64.pushedMemory s 6
  live : t.ms = none

private theorem setup_effect (s : Cpu) (live : s.ms = none) :
    let t := execute setup s
    t = {s with
      regs := ((s.regs.set .rbx (s.regs.get .rdx)).set .r15 (s.rip + 0xef7#64)).set .r14 (s.rip + 0x1007#64)
      rip := s.rip + 17#64} := by
  have mov (before : Cpu) (running : before.ms = none) :
      X86.step (moveArgument .rbx .rdx) before =
        {before with regs := before.regs.set .rbx (before.regs.get .rdx), rip := before.rip + 3#64} := by
    simp [moveArgument, X86.step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]
  have lea (before : Cpu) (r : GPR) (offset : Val) (running : before.ms = none) :
      X86.step ⟨.lea .q r {ripRel := true, disp := offset}, 7⟩ before =
        {before with regs := before.regs.set r (before.rip + 7#64 + offset), rip := before.rip + 7#64} := by
    simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
      Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]
  simp only [setup, execute, List.foldl_cons, List.foldl_nil, mov _ live]
  let one : Cpu := {s with regs := s.regs.set .rbx (s.regs.get .rdx), rip := s.rip + 3#64}
  let two : Cpu := {one with regs := one.regs.set .r15 (one.rip + 7#64 + 0xeed#64), rip := one.rip + 7#64}
  change X86.step ⟨.lea .q .r14 {ripRel := true, disp := 0xff6#64}, 7⟩
    (X86.step ⟨.lea .q .r15 {ripRel := true, disp := 0xeed#64}, 7⟩ one) = _
  rw [lea one .r15 0xeed#64 (show one.ms = none from live)]
  change X86.step ⟨.lea .q .r14 {ripRel := true, disp := 0xff6#64}, 7⟩ two = _
  rw [lea two .r14 0xff6#64 (show two.ms = none from live)]
  simp only [one, two, BitVec.add_assoc, BitVec.reduceAdd]

theorem open_frame_effect (s : Cpu) (live : s.ms = none) : Opened s (openFrame s) := by
  let saved := enteredCaller s 456#64 7
  have savedState := entered_caller_state s 456#64 7
  have ready : saved.ms = none := savedState.1.trans live
  have frame : execute enter s = saved :=
    caller_enter_execution s 456#64 7 live
  rw [openFrame, execute_append, frame, setup_effect saved ready]
  have regs : saved.regs = s.regs.set .rsp (Crypto.Poly1305.X86_64.callerStack s 456#64) :=
    savedState.2.2.1
  have pc : saved.rip = s.rip + 17#64 := savedState.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, savedState.2.2.2, ready⟩
  · change saved.rip + 17#64 = _
    rw [pc]
    bv_omega
  · change (((saved.regs.set .rbx _).set .r15 _).set .r14 _).get .rsp = _
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack,
      BitVec.sub_sub]
  · change (((saved.regs.set .rbx (saved.regs.get .rdx)).set .r15 _).set .r14 _).get .rbx = _
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · change (((saved.regs.set .rbx _).set .r15 _).set .r14 _).get .rdi = _
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · change (((saved.regs.set .rbx _).set .r15 _).set .r14 _).get .rsi = _
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · change (((saved.regs.set .rbx _).set .r15 (saved.rip + 0xef7#64)).set .r14 _).get .r15 = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r14 ≠ .r15), Regs.get_set_same, pc]
    bv_omega
  · change (((saved.regs.set .rbx _).set .r15 _).set .r14 (saved.rip + 0x1007#64)).get .r14 = _
    rw [Regs.get_set_same, pc]
    bv_omega

end Crypto.Secp256k1.PointAdd.X86_64
