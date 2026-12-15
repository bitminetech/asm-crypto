import Proofs.BlsG2Add.X86CompareValue

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG2Double.X86_64 (testWord fold_effect reduceOne)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG2Double (zeroPair zero_components)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.X86_64 (byteView byteView_read64)

def scanStart (s : Cpu) (r : GPR) := execute (scanInit r) s

theorem scan_start (s : Cpu) (r : GPR) (live : s.ms = none) :
    scanStart s r = {s with
      regs := (s.regs.set .rcx (s.regs.get r + 192#64)).set .rax 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}
      rip := s.rip+9#64 } := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
    (step ⟨.lea .q .rcx (fromReg r 192),7⟩ s) = _
  rw [lea_reg _ _ _ _ _ live,step_xor_reg_reg .d .rax .rax (by exact live)]
  simp [Value.writeView,Value.trunc,BitVec.add_assoc]

def scanFold : Nat → Cpu → Cpu
  | 0,s => s
  | n+1,s => execute testWord (scanFold n s)

def foldedOr (s : Cpu) (p : Val) : Nat → Val
  | 0 => s.regs.get .rax
  | n+1 => foldedOr s p n ||| s.mem.readSize .q (p+BitVec.ofNat 64 (8 * n))

structure ScanFolded (s t : Cpu) (n : Nat) : Prop where
  value : t.regs.get .rax = foldedOr s (s.regs.get .rcx) n
  cursor : t.regs.get .rcx = s.regs.get .rcx+BitVec.ofNat 64 (8*n)
  memory : t.mem = s.mem
  keeps (r : GPR) : r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r
  rip : t.rip = s.rip+BitVec.ofNat 64 (7*n)
  live : t.ms = none

theorem scanned_fold (s : Cpu) (live : s.ms = none) (n : Nat) : ScanFolded s (scanFold n s) n := by
  induction n with
  | zero => exact ⟨rfl,by simp [scanFold],rfl,fun _ _ _ => rfl,by simp [scanFold],live⟩
  | succ n ih =>
    change ScanFolded s (execute testWord (scanFold n s)) (n+1)
    rw [fold_effect _ ih.live]
    refine ⟨?_,?_,ih.memory,?_,?_,ih.live⟩
    · simp [reduceOne,Regs.get_set_same,Regs.get_set_ne,ih.value,ih.cursor,ih.memory,foldedOr]
    · simp [Regs.get_set_same,ih.cursor,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · intro r a b
      rw [Regs.get_set_ne _ _ _ _ (Ne.symm b),Regs.get_set_ne _ _ _ _ (Ne.symm a)]
      exact ih.keeps r a b
    · rw [ih.rip,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

theorem scan_repeats (s : Cpu) (n : Nat) :
    execute (List.replicate n testWord).flatten s = scanFold n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show List.replicate (n+1) testWord = List.replicate n testWord ++ [testWord] from
      List.replicate_succ',List.flatten_append,execute_append,ih]
    rfl

theorem scan_value (s : Cpu) (source dst : GPR) (live : s.ms = none) :
    let t := execute (scanCode source dst) s
    t.regs.get dst = mask (zeroPair (readFp2 (byteView s.mem) (s.regs.get source+192#64)).values) ∧
      t.mem = s.mem ∧ t.rip = s.rip+107#64 ∧ t.ms = none := by
  let init := scanStart s source
  have loc : init.rip = s.rip+9#64 := by unfold init; rw [scan_start _ _ live]
  have input : init.regs.get .rcx = s.regs.get source+192#64 := by
    unfold init; rw [scan_start _ _ live]; simp [Regs.get_set_same,Regs.get_set_ne]
  have clear : init.regs.get .rax = 0#64 := by unfold init; rw [scan_start _ _ live,Regs.get_set_same]; rfl
  have mem : init.mem = s.mem := by unfold init; rw [scan_start _ _ live]
  have started : init.ms = none := by unfold init; rw [scan_start _ _ live]; exact live
  have scanned := scanned_fold init started 12
  let words := readFp2 (byteView s.mem) (s.regs.get source+192#64)
  have folded : (scanFold 12 init).regs.get .rax = words.c0.orReduce ||| words.c1.orReduce := by
    rw [scanned.value,input]
    simp [words,foldedOr,readFp2,readWords,Words.orReduce,byteView_read64,BitVec.or_assoc,BitVec.add_assoc,clear,mem]
  unfold scanCode
  rw [execute_append,execute_append,scan_repeats]
  obtain ⟨value,finalMem,finalPC,running⟩ := mask_accumulator (scanFold 12 init) dst scanned.live
  refine ⟨value.trans (congrArg mask (by rw [folded]; exact zero_components _ _)),
    finalMem.trans (scanned.memory.trans mem), finalPC.trans ?_,running⟩
  rw [scanned.rip,loc,BitVec.add_assoc,BitVec.add_assoc]
  rfl

end Crypto.BlsG2Add.X86_64
