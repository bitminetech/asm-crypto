import Proofs.BlsPsi.X86ADXMultiplierSetup

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def negateSetup (y : Bool) : List Instr :=
  [moveAddress .rdi .rsp (coordinateOffset y+48#64) (if y then 8 else 5),
    moveAddress .rsi .rsp 240#64 8]

def multiplySetup (y : Bool) : List Instr :=
  [moveAddress .rdi .r12 (coordinateOffset y) (if y then 5 else 4),
    moveAddress .rsi .rsp 192#64 8,
    moveAddress .rdx .rsp (coordinateOffset y) (if y then 5 else 4)]

def negateSite (y : Bool) : Nat := if y then 381 else 245
def multiplySite (y : Bool) : Nat := if y then 402 else 263

theorem negateSetup_checked (y : Bool) :
    checkPacket (negateSite y) (negateSetup y) = true := by cases y <;> decide +kernel

theorem multiplySetup_checked (y : Bool) :
    checkPacket (multiplySite y) (multiplySetup y) = true := by cases y <;> decide +kernel

theorem negate_setup (y : Bool) (s : Cpu) (live : s.ms = none) :
    execute (negateSetup y) s = {s with
      regs := (s.regs.set .rdi (s.regs.get .rsp+coordinateOffset y+48#64)).set .rsi
        (s.regs.get .rsp+240#64)
      rip := s.rip+(if y then 16#64 else 13#64)} := by
  change step (moveAddress .rsi .rsp 240#64 8)
    (step (moveAddress .rdi .rsp (coordinateOffset y+48#64) (if y then 8 else 5)) s) = _
  rw [show step (moveAddress .rdi .rsp (coordinateOffset y+48#64) (if y then 8 else 5)) s = _ from
    lea_reg s .rdi .rsp (coordinateOffset y+48#64) (if y then 8 else 5) live]
  rw [show step (moveAddress .rsi .rsp 240#64 8) _ = _ from lea_reg _ .rsi .rsp 240#64 8 (by exact live)]
  cases y <;> simp (config := {decide := true}) [Regs.get_set_ne, coordinateOffset, BitVec.add_assoc]

theorem multiply_setup (y : Bool) (s : Cpu) (live : s.ms = none) :
    execute (multiplySetup y) s = {s with
      regs := ((s.regs.set .rdi (s.regs.get .r12+coordinateOffset y)).set .rsi
        (s.regs.get .rsp+192#64)).set .rdx (s.regs.get .rsp+coordinateOffset y)
      rip := s.rip+(if y then 18#64 else 16#64)} := by
  change step (moveAddress .rdx .rsp (coordinateOffset y) (if y then 5 else 4))
    (step (moveAddress .rsi .rsp 192#64 8)
    (step (moveAddress .rdi .r12 (coordinateOffset y) (if y then 5 else 4)) s)) = _
  rw [show step (moveAddress .rdi .r12 (coordinateOffset y) (if y then 5 else 4)) s = _ from
    lea_reg s .rdi .r12 (coordinateOffset y) (if y then 5 else 4) live]
  rw [show step (moveAddress .rsi .rsp 192#64 8) _ = _ from lea_reg _ .rsi .rsp 192#64 8 (by exact live)]
  rw [show step (moveAddress .rdx .rsp (coordinateOffset y) (if y then 5 else 4)) _ = _ from
    lea_reg _ .rdx .rsp (coordinateOffset y) (if y then 5 else 4) (by exact live)]
  cases y <;> simp (config := {decide := true}) [Regs.get_set_ne, coordinateOffset, BitVec.add_assoc]

theorem negate_setup_replay {base : Val} {a : Authority} {s : Cpu} (y : Bool)
    (pc : s.rip = base+BitVec.ofNat 64 (negateSite y)) (live : s.ms = none)
    (mapped : loaded x86ADXInstructions base s) (code : CodeAuthority x86ADXInstructions base a) :
    LinkedReplay (wrapper base) a s (localTrace (negateSetup y) s) (execute (negateSetup y) s) := by
  have running : (execute (negateSetup y) s).ms = none :=
    (congrArg Cpu.ms (negate_setup y s live)).trans live
  apply walk_local (negateSetup_checked y) (by cases y <;> decide +kernel) pc mapped code _ running
  cases y <;> exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem multiply_setup_replay {base : Val} {a : Authority} {s : Cpu} (y : Bool)
    (pc : s.rip = base+BitVec.ofNat 64 (multiplySite y)) (live : s.ms = none)
    (mapped : loaded x86ADXInstructions base s) (code : CodeAuthority x86ADXInstructions base a) :
    LinkedReplay (wrapper base) a s (localTrace (multiplySetup y) s) (execute (multiplySetup y) s) := by
  have running : (execute (multiplySetup y) s).ms = none :=
    (congrArg Cpu.ms (multiply_setup y s live)).trans live
  apply walk_local (multiplySetup_checked y) (by cases y <;> decide +kernel) pc mapped code _ running
  cases y <;> exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

end Crypto.BlsPsi.X86_64.ADX
