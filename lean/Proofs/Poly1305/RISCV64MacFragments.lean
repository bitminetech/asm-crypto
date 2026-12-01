import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.Poly1305.RISCV64PolyCalls
import Proofs.Poly1305.MarkedTail

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU)

def macHeader : List Op :=
  [scalar (.add 9#5 0#5 10#5) 2, scalar (.load .double 5#5 11#5 8#64) 4,
   scalar (.add 18#5 11#5 5#5) 4, scalar (.load .double 20#5 11#5 16#64) 4,
   scalar (.add 19#5 0#5 12#5) 2, scalar (.add 10#5 0#5 2#5) 2, scalar (.add 11#5 0#5 9#5) 2]

def macFullArgs : List Op :=
  [scalar (.add 10#5 0#5 2#5) 2, scalar (.add 11#5 0#5 18#5) 2,
   scalar (.andi 12#5 20#5 (-16#64)) 4, scalar (.addi 13#5 0#5 1#64) 2]

def macTailGuard : List Op :=
  [scalar (.andi 21#5 20#5 15#64) 4, scalar (.branch .eq 21#5 0#5 60#64) 4]

def macTailSetup : List Op :=
  [scalar (.store .double 0#5 2#5 64#64) 2, scalar (.store .double 0#5 2#5 72#64) 2,
   scalar (.andi 6#5 20#5 (-16#64)) 4, scalar (.add 6#5 6#5 18#5) 2, scalar (.addi 7#5 0#5 0#64) 2]

def macTailCopy : List Op :=
  [scalar (.add 28#5 6#5 7#5) 4, scalar (.load .byte 28#5 28#5 0#64) 4,
   scalar (.add 29#5 2#5 7#5) 4, scalar (.store .byte 28#5 29#5 64#64) 4,
   scalar (.addi 7#5 7#5 1#64) 2, scalar (.branch .ltu 7#5 21#5 (-18#64)) 4]

def macTailArgs : List Op :=
  [scalar (.add 29#5 2#5 21#5) 4, scalar (.addi 28#5 0#5 1#64) 2, scalar (.store .byte 28#5 29#5 64#64) 4,
   scalar (.add 10#5 0#5 2#5) 2, scalar (.addi 11#5 2#5 64#64) 2,
   scalar (.addi 12#5 0#5 16#64) 2, scalar (.addi 13#5 0#5 0#64) 2]

def macEmitArgs : List Op := [scalar (.add 10#5 0#5 2#5) 2, scalar (.add 11#5 0#5 19#5) 2]

def macSuccess : List Op := [scalar (.addi 10#5 0#5 0#64) 2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
theorem mac_fragments_checked :
    checkFragment macInstructions 0x1c macHeader = true ∧
    checkFragment macInstructions 0x34 macFullArgs = true ∧
    checkFragment macInstructions 0x42 macTailGuard = true ∧
    checkFragment macInstructions 0x4a macTailSetup = true ∧
    checkFragment macInstructions 0x56 macTailCopy = true ∧
    checkFragment macInstructions 0x6c macTailArgs = true ∧
    checkFragment macInstructions 0x82 macEmitArgs = true ∧
    checkFragment macInstructions 0x8a macSuccess = true := by decide +kernel

macro "rv_mac_eval" : tactic => `(tactic|
  simp (config := {decide := true}) [execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Width.store, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.reg_zero,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write,
    BitVec.ult_eq_decide, BitVec.add_assoc, BitVec.truncate_eq_setWidth])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem mac_header_effect (s : CPU) :
    let out := execute macHeader s
    out.mem = s.mem ∧ out.pc = s.pc + 20#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 18#5 = s.reg 11#5 + s.mem.read64 (s.reg 11#5 + 8#64) ∧
      out.reg 20#5 = s.mem.read64 (s.reg 11#5 + 16#64) ∧ out.reg 19#5 = s.reg 12#5 ∧
      out.reg 10#5 = s.reg 2#5 ∧ out.reg 11#5 = s.reg 10#5 := by
  simp only [macHeader]
  rv_mac_eval

theorem mac_full_args_effect (s : CPU) :
    let out := execute macFullArgs s
    out.mem = s.mem ∧ out.pc = s.pc + 10#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 10#5 = s.reg 2#5 ∧ out.reg 11#5 = s.reg 18#5 ∧
      out.reg 12#5 = (s.reg 20#5 &&& (-16#64)) ∧ out.reg 13#5 = 1#64 ∧
      out.reg 18#5 = s.reg 18#5 ∧ out.reg 19#5 = s.reg 19#5 ∧ out.reg 20#5 = s.reg 20#5 := by
  simp only [macFullArgs]
  rv_mac_eval

def macTailCount (s : CPU) : Nat := (s.reg 21#5).toNat
def macTailTarget (s : CPU) : Word := s.reg 2#5 + 64#64
def macTailSource (s : CPU) : Word := s.reg 6#5

theorem mac_tail_guard_effect (s : CPU) :
    let out := execute macTailGuard s
    out.mem = s.mem ∧ out.pc = s.pc + (if (s.reg 20#5 &&& 15#64) = 0#64 then 64#64 else 8#64) ∧
      out.reg 21#5 = (s.reg 20#5 &&& 15#64) ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 18#5 = s.reg 18#5 ∧ out.reg 19#5 = s.reg 19#5 ∧ out.reg 20#5 = s.reg 20#5 := by
  simp only [macTailGuard]
  rv_mac_eval
  all_goals split <;> simp_all [BitVec.add_assoc]

theorem mac_tail_setup_effect (s : CPU) :
    let out := execute macTailSetup s
    out.mem = (s.mem.write64 (macTailTarget s) 0#64).write64 (macTailTarget s + 8#64) 0#64 ∧
      out.pc = s.pc + 12#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 7#5 = 0#64 ∧
      macTailSource out = s.reg 18#5 + (s.reg 20#5 &&& (-16#64)) ∧
      out.reg 21#5 = s.reg 21#5 ∧ out.reg 19#5 = s.reg 19#5 := by
  simp only [macTailSetup, macTailTarget, macTailSource]
  rv_mac_eval
  all_goals first | rfl | ac_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem mac_tail_copy_effect (s : CPU) :
    let index := s.reg 7#5
    let out := execute macTailCopy s
    out.mem = s.mem.write8 (macTailTarget s + index) (s.mem.read8 (macTailSource s + index)) ∧
      out.pc = (if (index + 1#64).toNat < macTailCount s then s.pc else s.pc + 22#64) ∧
      out.reg 7#5 = index + 1#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      macTailSource out = macTailSource s ∧ out.reg 19#5 = s.reg 19#5 ∧ out.reg 21#5 = s.reg 21#5 := by
  simp only [macTailCopy, macTailTarget, macTailSource, macTailCount]
  rv_mac_eval
  all_goals split <;> simp_all [BitVec.add_assoc]
  all_goals first | rfl | (congr 1; ac_rfl)

theorem mac_tail_args_effect (s : CPU) :
    let out := execute macTailArgs s
    out.mem = s.mem.write8 (macTailTarget s + s.reg 21#5) 1#8 ∧ out.pc = s.pc + 18#64 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 2#5 ∧ out.reg 11#5 = macTailTarget s ∧
      out.reg 12#5 = 16#64 ∧ out.reg 13#5 = 0#64 ∧ out.reg 19#5 = s.reg 19#5 := by
  simp only [macTailArgs, macTailTarget]
  rv_mac_eval
  all_goals first | rfl | (congr 1; ac_rfl)

theorem mac_emit_args_effect (s : CPU) :
    let out := execute macEmitArgs s
    out.mem = s.mem ∧ out.pc = s.pc + 4#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 10#5 = s.reg 2#5 ∧ out.reg 11#5 = s.reg 19#5 := by
  simp only [macEmitArgs]
  rv_mac_eval

end Crypto.Poly1305.RISCV64
