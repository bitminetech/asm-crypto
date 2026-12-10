import Proofs.BlsFpSignBit.X86StandardArithmetic
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.BlsFpSignBit.X86_64.StandardCall

open X86
open Crypto.BlsFpSignBit.Standard
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append save_word_effect)

def signCode : List Instr := difference ++ (compare ++ [readBorrow, widenBorrow, emit])
def signed (s : Cpu) : Cpu := execute signCode s

structure SignFacts (s : Cpu) : Prop where
  memory : (signed s).mem = s.mem.writeSize .q (s.regs.get .rbx) (signWord (readLimbs s.mem (s.regs.get .rsp)))
  stack : (signed s).regs.get .rsp = s.regs.get .rsp
  output : (signed s).regs.get .rbx = s.regs.get .rbx
  live : (signed s).ms = none
  pc : (signed s).rip = s.rip + 109#64

private theorem emit_effect (s : Cpu) (live : s.ms = none) :
    execute [readBorrow, widenBorrow, emit] s =
      { borrowWord s with
        mem := s.mem.writeSize .q (s.regs.get .rbx) (BitVec.ofNat 64 s.flags.cf.toNat)
        rip := s.rip + 9#64 } := by
  let low := step readBorrow s
  have lowStep := step_setcc_reg (s := s) (len := 3) .b .rax live
  have lowLive : low.ms = none := by
    change (step ⟨.setcc .b (.reg .rax), 3⟩ s).ms = none
    rw [lowStep]
    exact live
  have highStep := step_movx (s := low) (len := 3) .zero .d .b .rax .rax lowLive
  have ready : (borrowWord s).ms = none := by
    change (step widenBorrow low).ms = none
    rw [widenBorrow, highStep]
    exact lowLive
  have memory : (borrowWord s).mem = s.mem := by
    change (step widenBorrow low).mem = s.mem
    rw [widenBorrow, highStep]
    change (step ⟨.setcc .b (.reg .rax), 3⟩ s).mem = s.mem
    rw [lowStep]
  have out : (borrowWord s).regs.get .rbx = s.regs.get .rbx := by
    have hi : (step widenBorrow low).regs.get .rbx = low.regs.get .rbx := by
      rw [widenBorrow, highStep]
      exact Regs.get_set_ne low.regs .rax .rbx _ (by decide)
    have lo : low.regs.get .rbx = s.regs.get .rbx := by
      change (step ⟨.setcc .b (.reg .rax), 3⟩ s).regs.get .rbx = s.regs.get .rbx
      rw [lowStep]
      exact Regs.get_set_ne s.regs .rax .rbx _ (by decide)
    exact hi.trans lo
  have ip : (borrowWord s).rip = s.rip + 6#64 := by
    change (step widenBorrow low).rip = _
    rw [widenBorrow, highStep]
    change low.rip + 3#64 = _
    change (step ⟨.setcc .b (.reg .rax), 3⟩ s).rip + 3#64 = _
    rw [lowStep]
    simp only [BitVec.add_assoc]
    rfl
  change step emit (borrowWord s) = _
  rw [emit, save_word_effect _ _ _ _ _ ready, widened_value s live, memory, out, ip]
  simp only [BitVec.add_zero, BitVec.add_assoc]
  rfl

private theorem borrowed_frame (s : Cpu) (live : s.ms = none) :
    (borrowWord s).regs.get .rsp = s.regs.get .rsp ∧
      (borrowWord s).regs.get .rbx = s.regs.get .rbx ∧ (borrowWord s).ms = none := by
  let low := step readBorrow s
  have lowStep := step_setcc_reg (s := s) (len := 3) .b .rax live
  have lowLive : low.ms = none := by
    change (step ⟨.setcc .b (.reg .rax), 3⟩ s).ms = none
    rw [lowStep]
    exact live
  change let high := step widenBorrow low
    high.regs.get .rsp = s.regs.get .rsp ∧ high.regs.get .rbx = s.regs.get .rbx ∧ high.ms = none
  rw [widenBorrow, step_movx .zero .d .b .rax .rax lowLive]
  dsimp only [low, readBorrow]
  rw [lowStep]
  simp (config := {decide := true}) [Regs.get_set_ne, live]

attribute [local irreducible] signed borrowWord

set_option maxRecDepth 10000 in
theorem sign_effect (s : Cpu) (live : s.ms = none)
    (modulus : readLimbs s.mem (modulusPointer s) = modulusWords) : SignFacts s := by
  let sub := execute difference s
  let cmp := execute compare sub
  obtain ⟨diff, diffFrame, diffIP⟩ := difference_effect s live
  obtain ⟨test, cmpFrame, cmpIP⟩ := compare_effect sub diffFrame.live
  have frame := diffFrame.trans cmpFrame
  have flags : BitVec.ofNat 64 cmp.flags.cf.toNat = signWord (readLimbs s.mem (s.regs.get .rsp)) := by
    simp only [sub] at test
    rw [show cmp.flags.cf = _ from test, diff, modulus, diffFrame.memory, diffFrame.stack, signWord]
  have body : signed s = {borrowWord cmp with
      mem := cmp.mem.writeSize .q (cmp.regs.get .rbx) (BitVec.ofNat 64 cmp.flags.cf.toNat),
      rip := cmp.rip + 9#64} := by
    unfold signed signCode
    rw [execute_append, execute_append]
    exact emit_effect cmp frame.live
  have retained := borrowed_frame cmp frame.live
  constructor
  · rw [body]
    change cmp.mem.writeSize .q (cmp.regs.get .rbx) (BitVec.ofNat 64 cmp.flags.cf.toNat) = _
    rw [flags, frame.memory, frame.output]
  · rw [body]
    exact retained.1.trans frame.stack
  · rw [body]
    exact retained.2.1.trans frame.output
  · rw [body]
    exact retained.2.2
  · rw [body]
    change cmp.rip + 9#64 = _
    rw [show cmp.rip = _ from cmpIP, show sub.rip = _ from diffIP]
    simp only [BitVec.add_assoc]
    rfl

end Crypto.BlsFpSignBit.X86_64.StandardCall
