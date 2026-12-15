import Proofs.BlsG2Add.X86Mask

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5300000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append loadWord load_word_effect)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def pairDifference (s : Cpu) (left right : Val) : Val :=
  s.mem.readSize .q left ^^^ s.mem.readSize .q right

structure ComparisonStep (s out : Cpu) : Prop where
  acc : out.regs.get .rax = s.regs.get .rax ||| pairDifference s (s.regs.get .rcx) (s.regs.get .rdx)
  left : out.regs.get .rcx = s.regs.get .rcx+8#64
  right : out.regs.get .rdx = s.regs.get .rdx+8#64
  keeps (r : GPR) : r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → out.regs.get r = s.regs.get r
  memory : out.mem = s.mem
  rip : out.rip = s.rip+17#64
  live : out.ms = none

theorem comparison_step (s : Cpu) (live : s.ms = none) : ComparisonStep s (execute comparePair s) := by
  let load := step (loadQ .r8 (fromReg .rcx) 3) s
  have loaded := load_word_effect s .r8 .rcx 0 3 live
  have start : load = _ := loaded
  let combine := step ⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx)),3⟩ load
  have xor := step_xor_reg_op (s := load) (len := 3) .q .r8 false
    (.mem (fromReg .rdx)) (by rw [start]; exact live) rfl
  let reduce := step ⟨.bin .or .q (.reg .rax) (.reg .r8),3⟩ combine
  have accumulate := step_or_reg_op (s := combine) (len := 3) .q .rax false
    (.reg .r8) (by change combine.ms = none; rw [show combine = _ from xor,start]; exact live) rfl
  let left := step (leaQ .rcx (fromReg .rcx 8) 4) reduce
  have moveLeft := lea_reg reduce .rcx .rcx 8 4 (by
    change reduce.ms = none
    rw [show reduce = _ from accumulate,show combine = _ from xor,start]
    exact live)
  have moveRight := lea_reg left .rdx .rdx 8 4 (by
    change left.ms = none
    rw [show left = _ from moveLeft,show reduce = _ from accumulate,show combine = _ from xor,start]
    exact live)
  change ComparisonStep s (step (leaQ .rdx (fromReg .rdx 8) 4) left)
  rw [show step (leaQ .rdx (fromReg .rdx 8) 4) left = _ from moveRight,
      show left = _ from moveLeft,show reduce = _ from accumulate,show combine = _ from xor,start]
  constructor <;> (try intro r a b c d) <;>
    simp (config := {decide := true}) [pairDifference,Cpu.getReg,Cpu.readOperand,Cpu.readMem,Cpu.setReg,Cpu.setRip,Cpu.setFlags,
      Regs.get_set_same,Regs.get_set_ne,Value.trunc_q,Value.writeView_q,Ea.addr,Ea.offset,fromReg,
      BitVec.add_assoc,live, *] <;> simp [Regs.get_set_ne, Ne.symm, *]

def compared : Nat → Cpu → Cpu
  | 0,s => s
  | n+1,s => execute comparePair (compared n s)

def compareFold (s : Cpu) (left right : Val) : Nat → Val
  | 0 => s.regs.get .rax
  | n+1 => compareFold s left right n |||
      pairDifference s (left+BitVec.ofNat 64 (8 * n)) (right+BitVec.ofNat 64 (8 * n))

structure CompareFolded (s out : Cpu) (n : Nat) : Prop where
  acc : out.regs.get .rax = compareFold s (s.regs.get .rcx) (s.regs.get .rdx) n
  left : out.regs.get .rcx = s.regs.get .rcx+BitVec.ofNat 64 (8*n)
  right : out.regs.get .rdx = s.regs.get .rdx+BitVec.ofNat 64 (8*n)
  keeps (r : GPR) : r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → out.regs.get r = s.regs.get r
  memory : out.mem = s.mem
  rip : out.rip = s.rip+BitVec.ofNat 64 (17*n)
  live : out.ms = none

theorem compare_fold (s : Cpu) (live : s.ms = none) (n : Nat) : CompareFolded s (compared n s) n := by
  induction n with
  | zero => exact ⟨rfl,by simp [compared],by simp [compared],fun _ _ _ _ _ => rfl,rfl,by simp [compared],live⟩
  | succ n ih =>
    have next := comparison_step (compared n s) ih.live
    change CompareFolded s (execute comparePair (compared n s)) (n+1)
    refine ⟨?_,?_,?_,fun r h₁ h₂ h₃ h₄ => (next.keeps r h₁ h₂ h₃ h₄).trans (ih.keeps r h₁ h₂ h₃ h₄),
      next.memory.trans ih.memory,?_,next.live⟩
    · rw [next.acc,ih.acc,ih.left,ih.right]
      unfold pairDifference
      rw [ih.memory]
      rfl
    · rw [next.left,ih.left,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [next.right,ih.right,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [next.rip,ih.rip,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

theorem compare_repeats (s : Cpu) (n : Nat) :
    execute (List.replicate n comparePair).flatten s = compared n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show List.replicate (n+1) comparePair = List.replicate n comparePair ++ [comparePair] from
      List.replicate_succ',List.flatten_append,execute_append,ih]
    rfl

end Crypto.BlsG2Add.X86_64
