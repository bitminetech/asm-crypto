import Proofs.BlsG1InSubgroup.RISCVWrapperProbe
import Proofs.BlsG1Add.Predicates

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance pc_put pc_advance memory_advance)
open Crypto.Poly1305.RISCV64 (scalar execute)
open Crypto.BlsG1Double.RISCV64 (loop)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def compareArgs : List Crypto.Poly1305.RISCV64.Op :=
  [scalar (.addi 29 2 288) 4,scalar (.addi 30 2 240) 4,
   scalar (.addi 7 0 6) 2,scalar (.addi 5 0 0) 2]

def compareCycle : List Crypto.Poly1305.RISCV64.Op :=
  [scalar (.load .double 6 29 0) 4,scalar (.load .double 28 30 0) 4,
   scalar (.xor 6 6 28) 4,scalar (.or 5 5 6) 4,
   scalar (.addi 29 29 8) 2,scalar (.addi 30 30 8) 2,
   scalar (.addi 7 7 (-1#64)) 2,scalar (.branch .ne 7 0 (-22#64)) 4]

theorem compare_checked :
    checkFragment riscvInstructions 180 (compareArgs.map .core) = true ∧
    checkFragment riscvInstructions 192 (compareCycle.map .core) = true := by
  decide +kernel

def foldXor (m : Arm64.Memory) (left right acc : Addr) : Nat → Addr
  | 0 => acc
  | n+1 => foldXor m left right acc n |||
      (m.read64 (left+BitVec.ofNat 64 (8*n)) ^^^ m.read64 (right+BitVec.ofNat 64 (8*n)))

structure Cursors (s t : CPU) (n : Nat) : Prop where
  accumulator : t.reg 5#5 = foldXor s.mem (s.reg 29#5) (s.reg 30#5) (s.reg 5#5) n
  first : t.reg 29#5 = s.reg 29#5+BitVec.ofNat 64 (8*n)
  second : t.reg 30#5 = s.reg 30#5+BitVec.ofNat 64 (8*n)
  count : t.reg 7#5 = s.reg 7#5-BitVec.ofNat 64 n
  pc : t.pc = if n = 6 then s.pc+26#64 else s.pc
  mem : t.mem = s.mem

private theorem compare_step (s : CPU) :
    let t := execute compareCycle s
    t.reg 5#5 = s.reg 5#5 ||| (s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 30#5)) ∧
      t.reg 29#5 = s.reg 29#5+8#64 ∧ t.reg 30#5 = s.reg 30#5+8#64 ∧
      t.reg 7#5 = s.reg 7#5-1#64 ∧ t.mem = s.mem ∧
      t.pc = if s.reg 7#5 = 1#64 then s.pc+26#64 else s.pc := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  have one : s.reg 7#5 + 18446744073709551615#64 = 0#64 ↔ s.reg 7#5 = 1#64 := by bv_omega
  by_cases last : s.reg 7#5 = 1#64 <;>
    simp [compareCycle,execute,scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
      Crypto.RISCV64.Width.load,reg_put,reg_advance,pc_put,pc_advance,memory_advance,
      zero,one,last,BitVec.add_assoc,BitVec.sub_eq_add_neg] <;>
    simp [CPU.reg,CPU.put,CPU.advance]

theorem compare_loop (s : CPU) (initial : s.reg 7#5 = 6#64) (n : Nat) (within : n ≤ 6) :
    Cursors s (loop compareCycle n s) n := by
  induction n with
  | zero =>
    exact ⟨rfl,by simp [loop],by simp [loop],by simp [loop],rfl,rfl⟩
  | succ n ih =>
    let a := loop compareCycle n s
    have old := ih (by omega)
    obtain ⟨bits,first,second,count,mem,pc⟩ := compare_step a
    have last : a.reg 7#5 = 1#64 ↔ n+1 = 6 := by
      rw [show a.reg 7#5 = _ from old.count,initial]
      have exactSmall : ∀ i : Fin 6, (6#64-BitVec.ofNat 64 i.val = 1#64) ↔ i.val+1 = 6 := by decide +kernel
      exact exactSmall ⟨n,by omega⟩
    refine ⟨?_,?_,?_,?_,?_,mem.trans old.mem⟩
    · change (execute compareCycle a).reg 5#5 = _
      rw [bits,old.accumulator,old.first,old.second,old.mem,foldXor]
    · change (execute compareCycle a).reg 29#5 = _
      rw [first,old.first,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · change (execute compareCycle a).reg 30#5 = _
      rw [second,old.second,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · change (execute compareCycle a).reg 7#5 = _
      rw [count,old.count,BitVec.sub_sub,BitVec.ofNat_add]
    · change (execute compareCycle a).pc = _
      have before : a.pc = s.pc := old.pc.trans (if_neg (by omega))
      rw [pc,before]
      by_cases h : n+1 = 6
      · rw [if_pos (last.mpr h),if_pos h]
      · rw [if_neg (fun eq => h (last.mp eq)),if_neg h]

theorem compare_words (s : CPU) (count : s.reg 7#5 = 6#64) (zero : s.reg 5#5 = 0#64) :
    (loop compareCycle 6 s).reg 5#5 =
      (BlsG1Add.xorWords (readWords s.mem (s.reg 29#5)) (readWords s.mem (s.reg 30#5))).orReduce := by
  rw [(compare_loop s count 6 (by decide)).accumulator,zero]
  simp [foldXor,readWords,BlsG1Add.xorWords,Words.orReduce,BitVec.or_assoc]

#print axioms compare_checked
#print axioms compare_words

end Crypto.BlsG1InSubgroup.RISCV64
