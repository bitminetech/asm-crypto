import Proofs.BlsFp2Sqrt.X86Compare

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86
open Crypto.ChaCha20.X86_64 (execute)

structure CompareStep (s t : Cpu) (left : Nat) : Prop where
  lhs : t.regs.get .rcx = s.regs.get .rcx + 8#64
  rhs : t.regs.get .rdx = s.regs.get .rdx + 8#64
  counter : t.regs.get .r9 = BitVec.ofNat 64 left
  difference : t.regs.get .rax = s.regs.get .rax |||
    (s.mem.readSize .q (s.regs.get .rcx) ^^^ s.mem.readSize .q (s.regs.get .rdx))
  pc : t.rip = if left = 0 then s.rip + 22#64 else s.rip
  memory : t.mem = s.mem
  live : t.ms = none
  stable : ∀ r, r ≠ .rcx → r ≠ .rdx → r ≠ .rax → r ≠ .r8 → r ≠ .r9 →
    t.regs.get r = s.regs.get r

def decreased (s : Cpu) : Cpu := step decrement s

theorem decrement_state (s : Cpu) (live : s.ms = none) :
    decreased s = ((s.setFlags (Flags.dec .d (Value.trunc .d (s.regs.get .r9)) s.flags)).setReg .d .r9
      (Flags.subResult .d (Value.trunc .d (s.regs.get .r9)) 1)).setRip (s.rip + 3#64) :=
  step_dec_reg .d .r9 live

private theorem count_value (i : Fin 6) :
    Value.trunc .d (Flags.subResult .d (Value.trunc .d (BitVec.ofNat 64 (i.val+1))) 1) =
      BitVec.ofNat 64 i.val := by
  have all : ∀ j : Fin 6,
      Value.trunc .d (Flags.subResult .d (Value.trunc .d (BitVec.ofNat 64 (j.val+1))) 1) =
        BitVec.ofNat 64 j.val := by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel
  exact all i

private theorem zero_count (i : Fin 6) (f : Flags) :
    (Flags.dec .d (Value.trunc .d (BitVec.ofNat 64 (i.val+1))) f).zf = decide (i.val = 0) := by
  have all : ∀ j : Fin 6,
      (Flags.dec .d (Value.trunc .d (BitVec.ofNat 64 (j.val+1))) default).zf =
        decide (j.val = 0) := by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel
  exact all i

def comparisonIteration (s : Cpu) : Cpu := step repeatBranch (decreased (execute compareBody s))

private theorem compare_tail {s body : Cpu} (held : Compared s body) (i : Fin 6)
    (count : body.regs.get .r9 = BitVec.ofNat 64 (i.val+1)) (entry : canonical s.rip = true) :
    CompareStep s (step repeatBranch (decreased body)) i.val := by
  have eq := decrement_state body held.live
  have loweredPC : (decreased body).rip = s.rip + 20#64 := by
    rw [eq]
    change body.rip + 3#64 = _
    rw [held.pc, BitVec.add_assoc]
    rfl
  have loweredCount : (decreased body).regs.get .r9 = BitVec.ofNat 64 i.val := by
    rw [eq, Cpu.setRip, Cpu.setReg, Regs.get_set_same, Cpu.setFlags, count]
    exact count_value i
  have loweredZero : (decreased body).flags.zf = decide (i.val = 0) := by
    rw [eq]
    change (Flags.dec .d (Value.trunc .d (body.regs.get .r9)) body.flags).zf = _
    rw [count]
    exact zero_count i body.flags
  have target : (decreased body).rip + 2#64 + (-22#64) = s.rip := by
    rw [loweredPC, BitVec.add_assoc, BitVec.add_assoc]
    exact BitVec.add_zero _
  have alive : (decreased body).ms = none := (congrArg Cpu.ms eq).trans held.live
  have takes := step_jcc (len := 2) .ne (-22#64) alive (fun _ => by rw [target]; exact entry)
  have jumped : step repeatBranch (decreased body) =
      (decreased body).setRip (if i.val = 0 then s.rip + 22#64 else s.rip) := by
    rw [repeatBranch, takes, target, loweredPC, BitVec.add_assoc]
    have branchFlag (f : Flags) : Cc.ne.eval f = !f.zf := rfl
    rw [branchFlag, loweredZero]
    by_cases h : i.val = 0 <;> simp [h, Cpu.setRip]
  have keeps (r : GPR) (nr : .r9 ≠ r) :
      (decreased body).regs.get r = body.regs.get r := by
    rw [eq]
    exact Regs.get_set_ne _ _ _ _ nr
  rw [jumped]
  exact ⟨(keeps .rcx (by decide)).trans held.lhs, (keeps .rdx (by decide)).trans held.rhs,
    loweredCount, (keeps .rax (by decide)).trans held.difference, rfl,
    (congrArg Cpu.mem eq).trans held.memory, alive,
    fun r a b c d uncounted => (keeps r uncounted.symm).trans (held.still r a b c d)⟩

theorem compare_iteration (s : Cpu) (i : Fin 6) (live : s.ms = none)
    (count : s.regs.get .r9 = BitVec.ofNat 64 (i.val+1)) (entry : canonical s.rip = true) :
    CompareStep s (comparisonIteration s) i.val :=
  let head := compare_body_effect s live
  compare_tail head i (head.counter.trans count) entry

end Crypto.BlsFp2Sqrt.X86_64
