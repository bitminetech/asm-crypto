import Proofs.BlsG2Add.X86Compare
import Proofs.BlsG2Double.ZeroWords
import Proofs.BlsFp6Mul.ARMAddSub

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)


private def xorWords (a b : Words) : Words :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3, a.w4 ^^^ b.w4, a.w5 ^^^ b.w5⟩

private theorem equality_reduce (a b : Words) :
    ((xorWords a b).orReduce == 0) = (a.value == b.value) := by
  have xorZero (x y : Val) : x ^^^ y = 0 ↔ x = y := BitVec.xor_eq_zero_iff
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  simp only [xorWords, Words.orReduce, BitVec.or_eq_zero_iff, xorZero]
  constructor
  · intro all
    cases a
    cases b
    simp_all
  · intro same
    rw [Crypto.BlsFp6Mul.ARM64.words_injective _ _ same]
    simp

theorem mask_accumulator (s : Cpu) (r : GPR) (live : s.ms = none) :
    let t := execute (maskCode r) s
    t.regs.get r = mask (s.regs.get .rax == 0#64) ∧ t.mem = s.mem ∧ t.rip = s.rip+14#64 ∧ t.ms = none := by
  let tested := step BlsG2Double.X86_64.compare s
  have checked := step_test_reg_reg (s := s) (len := 3) .q .rax .rax (show Live s from live)
  have flag : tested.flags.zf = (s.regs.get .rax == 0#64) := by
    change (step BlsG2Double.X86_64.compare s).flags.zf = _
    rw [BlsG2Double.X86_64.compare,checked]
    simp [Flags.logic,Flags.fromResult,Cpu.getReg,Value.isZero]
  have run := mask_value tested r (by
    change (step BlsG2Double.X86_64.compare s).ms = none
    rw [BlsG2Double.X86_64.compare,checked]
    exact live)
  obtain ⟨reg,mem,pc,finalLive⟩ := run
  have memory : tested.mem = s.mem := by change (step BlsG2Double.X86_64.compare s).mem = _; rw [BlsG2Double.X86_64.compare,checked]
  have next : tested.rip = s.rip+3#64 := by change (step BlsG2Double.X86_64.compare s).rip = _; rw [BlsG2Double.X86_64.compare,checked]
  change (execute (maskOps r) tested).regs.get r = _ ∧ (execute (maskOps r) tested).mem = _ ∧
    (execute (maskOps r) tested).rip = _ ∧ (execute (maskOps r) tested).ms = _
  exact ⟨reg.trans (congrArg mask flag),mem.trans memory,
    pc.trans (by rw [next,BitVec.add_assoc]; rfl),finalLive⟩

theorem compared_value (s : Cpu) (live : s.ms = none) (clear : s.regs.get .rax = 0#64) :
    ((compared 12 s).regs.get .rax == 0#64) =
      pairEqual (readFp2 (byteView s.mem) (s.regs.get .rcx)).values
        (readFp2 (byteView s.mem) (s.regs.get .rdx)).values := by
  rw [(compare_fold s live 12).acc]
  have exactWords : compareFold s (s.regs.get .rcx) (s.regs.get .rdx) 12 =
    ((xorWords (readWords (byteView s.mem) (s.regs.get .rcx)) (readWords (byteView s.mem) (s.regs.get .rdx))).orReduce |||
     (xorWords (readWords (byteView s.mem) (s.regs.get .rcx+48#64))
      (readWords (byteView s.mem) (s.regs.get .rdx+48#64))).orReduce) := by
    simp [compareFold,pairDifference,clear,readWords,xorWords,Words.orReduce,BitVec.or_assoc,BitVec.add_assoc,byteView_read64]
  rw [exactWords]
  have splitOr (x y : Val) : ((x ||| y) == 0#64) = ((x == 0#64) && (y == 0#64)) := by
    rw [Bool.eq_iff_iff,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,beq_iff_eq,BitVec.or_eq_zero_iff]
  exact (splitOr _ _).trans (congrArg₂ (· && ·) (equality_reduce _ _) (equality_reduce _ _))

def comparisonInit (s : Cpu) (left right : Val) : Cpu :=
  execute [leaQ .rcx (fromReg .rsp left) 8,leaQ .rdx (fromReg .rsp right) 8,zeroReg .rax] s

theorem comparison_init (s : Cpu) (left right : Val) (live : s.ms = none) :
    let out := comparisonInit s left right
    out.regs.get .rcx = s.regs.get .rsp+left ∧ out.regs.get .rdx = s.regs.get .rsp+right ∧
      out.regs.get .rax = 0#64 ∧ out.mem = s.mem ∧ out.rip = s.rip+18#64 ∧ out.ms = none := by
  let p := step (leaQ .rcx (fromReg .rsp left) 8) s
  let q := step (leaQ .rdx (fromReg .rsp right) 8) p
  have first : p = _ := lea_reg s .rcx .rsp left 8 live
  have second : q = _ := lea_reg p .rdx .rsp right 8 (by rw [first]; exact live)
  have last := step_xor_reg_reg (s := q) (len := 2) .d .rax .rax (by rw [second,first]; exact live)
  change (step (zeroReg .rax) q).regs.get .rcx = _ ∧ (step (zeroReg .rax) q).regs.get .rdx = _ ∧
    (step (zeroReg .rax) q).regs.get .rax = _ ∧ (step (zeroReg .rax) q).mem = _ ∧
    (step (zeroReg .rax) q).rip = _ ∧ (step (zeroReg .rax) q).ms = _
  rw [zeroReg,last,second,first]
  simp [Regs.get_set_same,Regs.get_set_ne,Value.writeView,Value.trunc,Cpu.getReg,
    Ne.symm (show GPR.rcx ≠ GPR.rax by decide),BitVec.add_assoc,live]

theorem comparison_value (s : Cpu) (left right : Val) (d : GPR) (live : s.ms = none) :
    let t := execute (compareCode left right d) s
    t.regs.get d = mask (pairEqual
      (readFp2 (byteView s.mem) (s.regs.get .rsp+left)).values
      (readFp2 (byteView s.mem) (s.regs.get .rsp+right)).values) ∧
    t.mem = s.mem ∧ t.rip = s.rip+236#64 ∧ t.ms = none := by
  let init := comparisonInit s left right
  let folded := compared 12 init
  obtain ⟨l,r,zero,mem,pc,running⟩ := comparison_init s left right live
  have foldedFacts := compare_fold init running 12
  have matched := compared_value init running zero
  change (folded.regs.get .rax == 0#64) = _ at matched
  rw [show init.mem = _ from mem,show init.regs.get .rcx = _ from l,show init.regs.get .rdx = _ from r] at matched
  unfold compareCode
  rw [execute_append,execute_append,compare_repeats]
  obtain ⟨value,finalMem,finalPC,done⟩ := mask_accumulator folded d foldedFacts.live
  exact ⟨value.trans (congrArg mask matched),finalMem.trans (foldedFacts.memory.trans mem),
    finalPC.trans (by rw [show folded.rip = _ from foldedFacts.rip,show init.rip = _ from pc,BitVec.add_assoc,BitVec.add_assoc]; rfl),
    done⟩

end Crypto.BlsG2Add.X86_64
