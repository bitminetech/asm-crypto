import Proofs.Ed25519PointEncode.X86Entry

namespace Crypto.Ed25519.PointEncode.X86_64

open X86
open Crypto.Poly1305.X86_64 (move_effect)

def powerPrepared (s : Cpu) := run encodePowerArgs s

structure PowerArguments (s out : Cpu) : Prop where
  point : out.regs.get .rbp = s.regs.get .rdi
  destination : out.regs.get .rbx = s.regs.get .rsi
  source : out.regs.get .rdi = s.regs.get .rdi + 64#64
  exponent : out.regs.get .rsi = s.rip + 2354#64
  inverse : out.regs.get .rdx = s.regs.get .rsp
  stack : out.regs.get .rsp = s.regs.get .rsp
  pc : out.rip = s.rip + 20#64
  live : out.ms = none
  memory : out.mem = s.mem

theorem argumentMove (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (encoderMov dst src) s = {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64} :=
  move_effect s dst src live

theorem argumentAddress (s : Cpu) (dst src : GPR) (off len : Nat) (live : s.ms = none) :
    step (encoderLea dst src off len) s =
      {s with regs := s.regs.set dst (s.regs.get src + BitVec.ofNat 64 off), rip := s.rip + BitVec.ofNat 64 len} := by
  unfold encoderLea
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

private theorem exponentAddress (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rsi {ripRel := true, disp := 2337#64}, 7⟩ s =
      {s with regs := s.regs.set .rsi (s.rip + 7#64 + 2337#64), rip := s.rip + 7#64} := by
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem powerArguments (s : Cpu) (live : s.ms = none) : PowerArguments s (powerPrepared s) := by
  let a := step (encoderMov .rbx .rsi) s
  let b := step (encoderMov .rbp .rdi) a
  let c := step (encoderLea .rdi .rbp 64 4) b
  let d := step ⟨.lea .q .rsi {ripRel := true, disp := 2337#64}, 7⟩ c
  have aShape := argumentMove s .rbx .rsi live
  have bShape := argumentMove a .rbp .rdi ((congrArg Cpu.ms aShape).trans live)
  have bLive := (congrArg Cpu.ms bShape).trans ((congrArg Cpu.ms aShape).trans live)
  have cShape := argumentAddress b .rdi .rbp 64 4 bLive
  have cLive := (congrArg Cpu.ms cShape).trans bLive
  have dShape := exponentAddress c cLive
  have last := argumentMove d .rdx .rsp ((congrArg Cpu.ms dShape).trans cLive)
  change PowerArguments s (step (encoderMov .rdx .rsp) d)
  rw [last, show d = _ from dShape, show c = _ from cShape, show b = _ from bShape, show a = _ from aShape]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, live]

end Crypto.Ed25519.PointEncode.X86_64
