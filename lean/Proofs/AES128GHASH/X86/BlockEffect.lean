import Proofs.AES128GHASH.X86.Block

namespace AES128GHASH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

def loopRegs : List GPR := [.rsp, .rbp, .r10, .r11]

theorem arithmetic_keeps (s : Cpu) (live : s.ms = none) (r : GPR)
    (keep : r ∈ .rdx :: .rcx :: loopRegs) : (run bodyInstructions s).regs.get r = s.regs.get r := by
  rw [(run_effect bodyInstructions s live).1]
  simp only [loopRegs, List.mem_cons, List.not_mem_nil] at keep
  rcases keep with rfl | rfl | rfl | rfl | rfl | rfl | impossible <;> (first | contradiction | simp (config := {decide := true}) [bodyInstructions, runRegs, BodyInstruction.onRegisters, Regs.get_set_ne])

theorem multiply_keeps (s : Cpu) (live : s.ms = none) (pc : canonical s.rip = true)
    (rounds : s.regs.get .rbx = 128#64) (empty : (values s.regs).sum = ⟨0, 0⟩)
    (n : Nat) (fit : n ≤ 128) (r : GPR) (keep : r ∈ .rdx :: .rcx :: loopRegs) :
    (multiply s n).regs.get r = s.regs.get r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := multiply s n
    let body := run bodyInstructions mid
    have progress := multiply_effect s live pc rounds empty n (by omega)
    have closed : mid.rip = s.rip := by
      simpa [show n ≠ 128 by omega] using progress.2.2.2.1
    obtain ⟨_, _, still, moved⟩ := body_effect mid progress.2.2.1
    have back : canonical (body.rip - 66#64) = true := by
      rw [show body.rip = _ from moved, BitVec.add_sub_cancel, closed]
      exact pc
    have notCounter : r ≠ .rbx := by
      intro eq
      subst r
      exact (show ¬GPR.rbx ∈ .rdx :: .rcx :: loopRegs by simp [loopRegs]) keep
    have after := (latch_effect body still back).2.2.2.2 r notCounter
    change (execute latch body).regs.get r = s.regs.get r
    exact after.trans ((arithmetic_keeps mid progress.2.2.1 r keep).trans (ih (by omega)))

private theorem append_execute (front back : List Instr) (s : Cpu) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp only [execute, List.foldl_append]

private theorem kept_initializer (s : Cpu) (live : s.ms = none) (r : GPR)
    (member : r ∈ .rdx :: .rcx :: loopRegs) : (execute prepareRounds s).regs.get r = s.regs.get r := by
  simp only [loopRegs, List.mem_cons, List.not_mem_nil] at member
  simp only [prepareRounds, execute, List.foldl_cons, List.foldl_nil]
  change (X86.step ⟨.mov .d (.reg .rbx) (.imm 128), 5⟩
    (X86.step (move .r15 .r11) (X86.step (move .r14 .r10)
      (X86.step ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩
        (X86.step ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩ s))))).regs.get r = _
  rw [step_xor_reg_reg _ .r12 _ live, step_xor_reg_reg _ .r13 _ (by exact live),
    move_effect _ .r14 .r10 (by exact live), move_effect _ .r15 .r11 (by exact live),
    step_mov_reg_imm _ _ _ (by exact live)]
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | impossible <;> (first | contradiction | simp (config := {decide := true}) only [Regs.get_set_ne])

def sourcePair (s : Cpu) : Limbs := limbsAt s.mem (s.regs.get .rdx)

structure Prepared (s out : Cpu) : Prop where
  values : AES128GHASH.X86_64.values out.regs =
    ⟨⟨(AES128GHASH.X86_64.values s.regs).input.high ^^^ (sourcePair s).high,
      (AES128GHASH.X86_64.values s.regs).input.low ^^^ (sourcePair s).low⟩,
      ⟨0, 0⟩, ⟨s.regs.get .r10, s.regs.get .r11⟩⟩
  rounds : out.regs.get .rbx = 128#64
  source : out.regs.get .rdx = s.regs.get .rdx + 16#64
  remaining : out.regs.get .rcx = s.regs.get .rcx - 16#64
  memory : out.mem = s.mem
  pc : out.rip = s.rip + 44#64
  active : out.ms = none
  direction : out.flags.df = s.flags.df
  regs : ∀ r ∈ loopRegs, out.regs.get r = s.regs.get r

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prepare_effect (s : Cpu) (live : s.ms = none) : Prepared s (execute prepareBlock s) := by
  let first := execute (absorb .r8 0 3) s
  let second := execute (absorb .r9 8 4) first
  let advanced := execute advanceBlock second
  let ready := execute prepareRounds advanced
  obtain ⟨high, firstMem, firstLive, firstDF, firstPc, firstKeep⟩ := absorb_effect s .r8 0 3 live (by decide)
  obtain ⟨low, secondMem, secondLive, secondDF, secondPc, secondKeep⟩ :=
    absorb_effect first .r9 8 4 firstLive (by decide)
  obtain ⟨ptr, cnt, movedMem, movedLive, movedDF, movedPc, movedKeep⟩ :=
    advance_block_effect second secondLive
  obtain ⟨initial, rounds, memory, readyLive, readyDF, readyPc⟩ := initialize_effect advanced movedLive
  have firstDX : first.regs.get .rdx = s.regs.get .rdx := firstKeep .rdx (by decide) (by decide)
  have other (r : GPR) (firstSafe : r ≠ .r8) (secondSafe : r ≠ .r9) (rax : r ≠ .rax) :
      second.regs.get r = s.regs.get r :=
    (secondKeep r secondSafe rax).trans (firstKeep r firstSafe rax)
  have whereIn : execute prepareBlock s = ready := by
    simp only [prepareBlock, append_execute, ready, advanced, second, first]
  rw [whereIn]
  have totalFrame (r : GPR) (held : r ∈ loopRegs) : ready.regs.get r = s.regs.get r := by
    have bound : r ∈ .rdx :: .rcx :: loopRegs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ held)
    have nonmember (x : GPR) (outside : ¬ x ∈ loopRegs) : r ≠ x :=
      fun eq => outside (eq ▸ held)
    exact (kept_initializer advanced movedLive r bound).trans
      ((movedKeep r (nonmember .rdx (by simp [loopRegs])) (nonmember .rcx (by simp [loopRegs]))).trans
        (other r (nonmember .r8 (by simp [loopRegs])) (nonmember .r9 (by simp [loopRegs])) (nonmember .rax (by simp [loopRegs]))))
  refine ⟨?_, rounds, ?_, ?_, memory.trans (movedMem.trans (secondMem.trans firstMem)), ?_,
    readyLive, readyDF.trans (movedDF.trans (secondDF.trans firstDF)), totalFrame⟩
  · have h : AES128GHASH.X86_64.values ready.regs = _ := initial
    change AES128GHASH.X86_64.values ready.regs = _
    rw [h]
    have sourceHigh : advanced.regs.get .r8 = (s.regs.get .r8 ^^^ (sourcePair s).high) := by
      rw [show advanced.regs.get .r8 = second.regs.get .r8 from movedKeep .r8 (by decide) (by decide),
        show second.regs.get .r8 = first.regs.get .r8 from secondKeep .r8 (by decide) (by decide)]
      have firstWord : first.regs.get .r8 =
          s.regs.get .r8 ^^^ Value.bswap .q (s.mem.readSize .q (s.regs.get .rdx + 0#64)) := high
      rw [BitVec.add_zero] at firstWord
      exact firstWord
    have sourceLow : advanced.regs.get .r9 = (s.regs.get .r9 ^^^ (sourcePair s).low) := by
      rw [show advanced.regs.get .r9 = second.regs.get .r9 from movedKeep .r9 (by decide) (by decide),
        show second.regs.get .r9 = _ from low, firstDX, show first.mem = _ from firstMem,
        firstKeep .r9 (by decide) (by decide)]
      rfl
    have midHi : advanced.regs.get .r10 = second.regs.get .r10 := movedKeep .r10 (by decide) (by decide)
    have midLo : advanced.regs.get .r11 = second.regs.get .r11 := movedKeep .r11 (by decide) (by decide)
    have keyHi : advanced.regs.get .r10 = s.regs.get .r10 :=
      midHi.trans (other .r10 (by decide) (by decide) (by decide))
    have keyLo : advanced.regs.get .r11 = s.regs.get .r11 :=
      midLo.trans (other .r11 (by decide) (by decide) (by decide))
    simp only [AES128GHASH.X86_64.values, sourceHigh, sourceLow, keyHi, keyLo]
  · exact (kept_initializer advanced movedLive .rdx (by simp [loopRegs])).trans
      (ptr.trans (congrArg (· + 16#64) (other .rdx (by decide) (by decide) (by decide))))
  · exact (kept_initializer advanced movedLive .rcx (by simp [loopRegs])).trans
      (cnt.trans (congrArg (· - 16#64) (other .rcx (by decide) (by decide) (by decide))))
  · rw [show ready.rip = _ from readyPc, show advanced.rip = _ from movedPc,
      show second.rip = _ from secondPc, show first.rip = _ from firstPc, BitVec.add_assoc,
      BitVec.add_assoc, BitVec.add_assoc]
    rfl

#print axioms prepare_effect
end AES128GHASH.X86_64
