import Proofs.HMACSHA256.FinishProfileCalls

namespace Crypto.HMACSHA256.X86_64

open X86 FinishProfile
open KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

def profileInnerCall (os : System) (fast : Bool) (base : Val) (s : Cpu) : Cpu :=
  (innerCallState s).setRip (x86SHATarget os fast base)

def profileOuterCall (os : System) (fast : Bool) (base : Val) (s : Cpu) : Cpu :=
  (outerCallState s).setRip (x86SHATarget os fast base)

theorem profile_finish_inner_call (os : System) (fast : Bool) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 0x11#64)
    (target : canonical (x86SHATarget os fast base) = true) :
    runRange (x86Finish os fast) 0x11 4 s = some (profileInnerCall os fast base s) := by
  let disp := BitVec.ofInt 64 (FinishProfile.x86SHAOffset os fast - FinishCallSite.inner.offset - 5)
  have decoded : decodeRange (x86Finish os fast) 0x11 4 = some [
      ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩,
      ⟨.lea .q .rsi { base := some .rsp, disp := 88#64 }, 5⟩, ⟨.call (.rel disp), 5⟩] := by
    cases os <;> cases fast <;> decide +kernel
  unfold runRange
  rw [decoded]
  let a := X86.step ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩ s
  have aEq := move_reg s .rbx .rsi 3 live
  have aLive : a.ms = none := by simp [a, aEq, live]
  let b := X86.step ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩ a
  have bEq := move_reg a .rbp .rdx 3 aLive
  have bLive : b.ms = none := by simp [b, bEq, aLive]
  let c := X86.step ⟨.lea .q .rsi { base := some .rsp, disp := 88#64 }, 5⟩ b
  have cEq := lea_stack b .rsi 88#64 5 bLive
  have cLive : c.ms = none := by simp [c, cEq, bLive]
  have branch : c.rip + 5#64 + disp = x86SHATarget os fast base := by
    have callPC : c.rip = base + BitVec.ofNat 64 FinishCallSite.inner.offset := by
      simp only [c, cEq, b, bEq, a, aEq, pc, BitVec.add_assoc]
      rfl
    rw [callPC]
    exact finish_call_target os fast base .inner
  change some (X86.step ⟨.call (.rel disp), 5⟩ c) = _
  rw [direct_call _ _ cLive (branch.symm ▸ target), branch]
  simp [profileInnerCall, innerCallState, c, cEq, b, bEq, a, aEq, Cpu.setRip, Cpu.push, Cpu.writeMem,
    Cpu.setReg, Value.writeView, BitVec.add_assoc]

theorem profile_finish_outer_call (os : System) (fast : Bool) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 0xa4#64)
    (target : canonical (x86SHATarget os fast base) = true) :
    runRange (x86Finish os fast) 0xa4 3 s = some (profileOuterCall os fast base s) := by
  let disp := BitVec.ofInt 64 (FinishProfile.x86SHAOffset os fast - FinishCallSite.outer.offset - 5)
  have decoded : decodeRange (x86Finish os fast) 0xa4 3 = some [
      ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
      ⟨.call (.rel disp), 5⟩] := by
    cases os <;> cases fast <;> decide +kernel
  unfold runRange
  rw [decoded]
  let a : Cpu := { s with regs := s.regs.set .rdi (s.regs.get .rsp), rip := s.rip + 3#64 }
  let b : Cpu := { a with regs := a.regs.set .rsi (a.regs.get .rbp), rip := a.rip + 3#64 }
  have aStep : X86.step ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩ s = a :=
    move_reg _ _ _ _ live
  have bStep : X86.step ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ a = b :=
    move_reg _ _ _ _ live
  have link : b.rip + 5#64 = s.rip + 11#64 := by
    simp only [b, a, BitVec.add_assoc]
    rfl
  have branch : b.rip + 5#64 + disp = x86SHATarget os fast base := by
    have callPC : b.rip = base + BitVec.ofNat 64 FinishCallSite.outer.offset := by
      simp only [b, a, pc, BitVec.add_assoc]
      rfl
    rw [callPC]
    exact finish_call_target os fast base .outer
  change some (X86.step ⟨.call (.rel disp), 5⟩
    (X86.step ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
      (X86.step ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩ s))) = _
  rw [aStep, bStep, direct_call b disp live (branch.symm ▸ target), branch, link]
  simp (config := { decide := true }) [profileOuterCall, outerCallState, b, a, Regs.get_set_ne, Cpu.push,
    Cpu.setRip, Cpu.setReg, Cpu.writeMem]

inductive FinishLocalRange : Nat → Nat → Prop where
  | prologue : FinishLocalRange 0 7
  | header : FinishLocalRange 0x21 3
  | mask : FinishLocalRange 0x3b 1
  | pad : FinishLocalRange 0x45 24
  | epilogue : FinishLocalRange 0xaf 8

theorem finish_local_decode (os : System) (fast : Bool) {off count : Nat} (part : FinishLocalRange off count) :
    decodeRange (x86Finish os fast) off count = decodeRange finish off count := by
  cases part <;> cases os <;> cases fast <;> decide +kernel

theorem finish_local_run (os : System) (fast : Bool) {off count : Nat} (part : FinishLocalRange off count)
    (s : Cpu) : runRange (x86Finish os fast) off count s = runRange finish off count s := by
  simp only [runRange, finish_local_decode os fast part]

end Crypto.HMACSHA256.X86_64
