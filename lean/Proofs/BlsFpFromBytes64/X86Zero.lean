import Proofs.BlsFpFromBytes64.X86Operands
import Proofs.Poly1305.X86AeadCode

namespace Crypto.BlsFpFromBytes64.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect saveWord save_word_effect execute_append)

def zeroSeed : List Instr :=
  [⟨.lea .q .rcx (fromReg .rsp 64), 5⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def zeroStep (s : Cpu) : Cpu :=
  { s with mem := s.mem.writeSize .q (s.regs.get .rcx) (s.regs.get .rax)
           regs := s.regs.set .rcx (s.regs.get .rcx + 8#64)
           rip := s.rip + 7#64 }

private theorem zero_rax (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = { s with
      regs := s.regs.set .rax 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} } := by
  rw [step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

theorem zero_step_effect (s : Cpu) (live : s.ms = none) :
    execute zeroSlot s = zeroStep s := by
  let stored := step (saveWord .rcx 0 .rax 3) s
  have store := save_word_effect s .rcx 0 .rax 3 live
  have still : stored.ms = none := by unfold stored; rw [store]; exact live
  change step (leaWord .rcx .rcx 8 4) stored = _
  rw [lea_word_effect stored .rcx .rcx 8 4 still]
  unfold stored
  rw [store]
  simp [zeroStep, BitVec.add_zero, BitVec.add_assoc]

def zeroedMemory (s : Cpu) : Mem :=
  let a := s.mem.writeSize .q (s.regs.get .rsp + 64#64) 0#64
  let b := a.writeSize .q (s.regs.get .rsp + 72#64) 0#64
  let c := b.writeSize .q (s.regs.get .rsp + 80#64) 0#64
  c.writeSize .q (s.regs.get .rsp + 88#64) 0#64

structure Cleared (s t : Cpu) : Prop where
  mem : t.mem = zeroedMemory s
  stack : t.regs.get .rsp = s.regs.get .rsp
  destination : t.regs.get .rbx = s.regs.get .rbx
  pc : t.rip = s.rip + 35#64
  live : t.ms = s.ms

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
theorem clear_effect (s : Cpu) (live : s.ms = none) : Cleared s (execute clearUpper s) := by
  have shape : clearUpper = zeroSeed ++ zeroSlot ++ zeroSlot ++ zeroSlot ++ zeroSlot := rfl
  let seeded := execute zeroSeed s
  let lea := step (leaWord .rcx .rsp 64 5) s
  have leaLive : lea.ms = none := by
    unfold lea
    rw [lea_word_effect _ _ _ _ _ live]
    exact live
  have seed :
      seeded = { lea with
        regs := (s.regs.set .rcx (s.regs.get .rsp + 64#64)).set .rax 0#64
        rip := s.rip + 7#64
        flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := {s.oracle with cursor := s.oracle.cursor + 1} } := by
    change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ lea = _
    rw [zero_rax _ leaLive]
    unfold lea
    rw [lea_word_effect _ _ _ _ _ live]
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  have seededLive : seeded.ms = none := by rw [seed]; exact leaLive
  have steps : execute clearUpper s = zeroStep (zeroStep (zeroStep (zeroStep seeded))) := by
    rw [shape, execute_append, execute_append, execute_append, execute_append]
    rw [zero_step_effect seeded seededLive, zero_step_effect (zeroStep seeded) seededLive,
      zero_step_effect (zeroStep (zeroStep seeded)) seededLive,
      zero_step_effect (zeroStep (zeroStep (zeroStep seeded))) seededLive]
  rw [steps, seed]
  unfold lea
  rw [lea_word_effect _ _ _ _ _ live]
  constructor <;>
    simp (config := {decide := true}) [zeroStep, zeroedMemory, Regs.get_set_same, Regs.get_set_ne,
      BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.BlsFpFromBytes64.X86_64
