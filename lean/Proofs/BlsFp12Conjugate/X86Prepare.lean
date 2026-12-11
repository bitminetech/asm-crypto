import Proofs.BlsFp12Conjugate.X86Copy
import Proofs.BlsFp12Conjugate.Halves

namespace Crypto.BlsFp12Conjugate.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp2Neg.X86_64 (move move_effect lea_reg)
open Crypto.Poly1305.X86_64
  (execute_append callerEnter enteredCaller entered_caller_state caller_enter_execution callerStack)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (byteView)

def input (s : Cpu) := s.regs.get .rdi
def output (s : Cpu) := s.regs.get .rsi
def beforeCall : List Instr := prepare ++ copy ++ highArgs

private def keepPointers : List Instr := [move .rbx .rsi, move .rbp .rdi]

private def remembered (s : Cpu) : Cpu :=
  {s with
    regs := (s.regs.set .rbx (s.regs.get .rsi)).set .rbp (s.regs.get .rdi)
    rip := s.rip + 6#64}

private theorem remember_effect (s : Cpu) (live : s.ms = none) :
    execute keepPointers s = remembered s := by
  simp (config := {decide := true}) [execute, keepPointers, remembered, move_effect, live,
    Regs.get_set_ne, BitVec.add_assoc]

structure Entry (s t : Cpu) : Prop where
  source : src t = input s
  target : dst t = output s
  left : t.regs.get .rbp = input s
  out : t.regs.get .rbx = output s
  pc : t.rip = s.rip + 27#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp - 56#64
  memory : t.mem = pushedMemory s 6

set_option maxRecDepth 10000 in
theorem entry (s : Cpu) (live : s.ms = none) : Entry s (execute prepare s) := by
  have split : prepare = callerEnter 8#64 4 ++ keepPointers ++
      [⟨.lea .q .rcx (fromReg .rbp 0), 4⟩, ⟨.lea .q .rdx (fromReg .rbx 0), 3⟩] := rfl
  rw [split, execute_append, execute_append, caller_enter_execution s _ _ live]
  let frame := enteredCaller s 8#64 4
  obtain ⟨state, pc, regs, mem⟩ := entered_caller_state s 8#64 4
  have wake : frame.ms = none := state.trans live
  rw [remember_effect _ wake]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [lea_reg _ .rcx .rbp 0 4 (by exact wake), lea_reg _ .rdx .rbx 0 3 (by exact wake)]
  refine ⟨?_, ?_, ?_, ?_, ?_, wake, ?_, mem⟩ <;>
    simp (config := {decide := true}) [src, dst, input, output, remembered, Regs.get_set_ne,
      frame, callerStack, BitVec.add_assoc, BitVec.sub_sub, pc, regs]

private theorem high_args (s : Cpu) (live : s.ms = none) :
    let out := execute highArgs s
    out.regs.get .rsi = highAddress (s.regs.get .rbx) ∧
    out.regs.get .rdi = highAddress (s.regs.get .rbp) ∧ out.rip = s.rip + 14#64 ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp := by
  simp only [highArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_reg _ .rdi .rbp 288 7 live, lea_reg _ .rsi .rbx 288 7 (by exact live)]
  simp (config := {decide := true}) [highAddress, Regs.get_set_ne, BitVec.add_assoc, live]

structure Prepared (s t : Cpu) : Prop where
  source : input t = highAddress (input s)
  target : output t = highAddress (output s)
  pc : t.rip = s.rip + 545#64
  memory : byteView t.mem = copyWords (byteView (pushedMemory s 6)) (output s) (input s) 36
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp - 56#64

attribute [local irreducible] execute

set_option maxRecDepth 10000 in
theorem prepared_effect (s : Cpu) (live : s.ms = none)
    (d : (whole (output s)).Valid) (r : (whole (input s)).Valid)
    (shares : output s = input s ∨ (whole (output s)).Disjoint (whole (input s))) :
    Prepared s (execute beforeCall s) := by
  let start := execute prepare s
  let copied := execute copy start
  have head : Entry s start := entry s live
  have runCopy : Copied start copied 36 := copy_prefix start head.live
    (by rw [head.target]; exact low_valid d)
    (by rw [head.source]; exact low_valid r)
    (by
      rw [head.target, head.source]
      rcases shares with aliasEqual | apart
      · exact Or.inl aliasEqual
      · exact Or.inr fun p both => apart p ⟨held_low both.1, held_low both.2⟩) 36 (by decide)
  obtain ⟨dst, src, pc, mem, running, stack⟩ := high_args copied runCopy.live
  rw [beforeCall, execute_append, execute_append]
  refine ⟨src.trans (congrArg highAddress (runCopy.srcSaved.trans head.left)),
    dst.trans (congrArg highAddress (runCopy.dstSaved.trans head.out)), ?_, ?_, running,
    stack.trans (runCopy.stack.trans head.stack)⟩
  · rw [pc, runCopy.pc, head.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [mem, runCopy.memory, head.memory, head.source, head.target]

end Crypto.BlsFp12Conjugate.X86_64
