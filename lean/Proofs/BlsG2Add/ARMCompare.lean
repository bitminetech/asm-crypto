import Proofs.BlsG2Add.ARMSelectCode
import Proofs.BlsG2Add.Selection
import Proofs.BlsG2Double.ARMZero
import Proofs.BlsFp6Mul.ARMAddSub

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.ChaCha20.ARM64 (execute)

abbrev Word := BitVec 64

private def xorWords (a b : Words) : Words :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3, a.w4 ^^^ b.w4, a.w5 ^^^ b.w5⟩

private theorem equality_reduce (a b : Words) :
    ((xorWords a b).orReduce == 0) = (a.value == b.value) := by
  have xorZero (x y : Word) : x ^^^ y = 0 ↔ x = y := BitVec.xor_eq_zero_iff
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

def leftAddress (s : State) (offset : BitVec 12) : Word :=
  s.sp + offset.zeroExtend 64

def rightAddress (s : State) (offset : BitVec 12) : Word :=
  s.sp + offset.zeroExtend 64

def comparedBody (left right : BitVec 12) (s : State) := runDecoded (compareWords left right) s

def compareFlags (left right : BitVec 12) : List Instr :=
  compareWords left right ++ [.addSubImm .W64 .SUBS .xzr .x15 0 false]

def PairReads (m : Arm64.Memory) (p : Word) : Prop :=
  ∀ i : Fin 12, m.canRead (p + BitVec.ofNat 64 (8 * i.val)) 8 = true
def compared (left right : BitVec 12) (s : State) := runDecoded (compareFlags left right) s

structure ComparedBody (s t : State) (lhs rhs : Word) : Prop where
  value : t.readReg64 .x15 = ((xorWords (readWords s.mem lhs) (readWords s.mem rhs)).orReduce |||
    (xorWords (readWords s.mem (lhs+48#64)) (readWords s.mem (rhs+48#64))).orReduce)
  mem : t.mem = s.mem
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 156
  live : t.status = s.status

private structure CompareStep (s t : State) : Prop where
  left : t.readReg64 .x13 = s.readReg64 .x13 + 16
  right : t.readReg64 .x14 = s.readReg64 .x14 + 16
  acc : t.readReg64 .x15 = s.readReg64 .x15 |||
      (s.mem.read64 (s.readReg64 .x13) ^^^ s.mem.read64 (s.readReg64 .x14)) |||
      (s.mem.read64 (s.readReg64 .x13 + 8) ^^^ s.mem.read64 (s.readReg64 .x14 + 8))
  mem : t.mem = s.mem
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 24
  live : t.status = s.status

private def loadedPair (s : State) (pointer low high : Reg) : State :=
  (((s.writeReg64 pointer (s.readReg64 pointer + 16)).writeReg64 low
    (s.mem.read64 (s.readReg64 pointer))).writeReg64 high
    (s.mem.read64 (s.readReg64 pointer + 8))).advancePC

private theorem load_first (s : State)
    (a : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x13 + 8) 8 = true) :
    execute (.ldp .W64 false .x9 .x10 (.PostIndex .x13 16)) s =
      loadedPair s .x13 .x9 .x10 := by
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read] at a b
  simp (config := {decide := true}) [execute, loadedPair, Arm64.execInstWithSvc, Arm64.execLdp,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, a, b]

private theorem load_second (s : State)
    (a : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x14 + 8) 8 = true) :
    execute (.ldp .W64 false .x11 .x12 (.PostIndex .x14 16)) s =
      loadedPair s .x14 .x11 .x12 := by
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read] at a b
  simp (config := {decide := true}) [execute, loadedPair, Arm64.execInstWithSvc, Arm64.execLdp,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, a, b]

private theorem compare_step (s : State)
    (a : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x13 + 8) 8 = true)
    (c : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (d : s.mem.canRead (s.readReg64 .x14 + 8) 8 = true) :
    CompareStep s (runDecoded comparePair s) := by
  let l := loadedPair s .x13 .x9 .x10
  have unread : l.mem = s.mem := rfl
  have right : l.readReg64 .x14 = s.readReg64 .x14 := by
    simp (config := {decide := true}) [l, loadedPair, State.writeReg64, State.writeReg, State.readReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, State.advancePC]
  have h : execute (.ldp .W64 false .x11 .x12 (.PostIndex .x14 16)) l = loadedPair l .x14 .x11 .x12 :=
    load_second l (by rwa [unread, right]) (by rwa [unread, right])
  change CompareStep s (runDecoded
    [.logicalShift .W64 .EOR .x9 .x9 .x11 .LSL 0, .logicalShift .W64 .EOR .x10 .x10 .x12 .LSL 0,
     .logicalShift .W64 .ORR .x15 .x15 .x9 .LSL 0, .logicalShift .W64 .ORR .x15 .x15 .x10 .LSL 0]
    (execute (.ldp .W64 false .x11 .x12 (.PostIndex .x14 16))
      (execute (.ldp .W64 false .x9 .x10 (.PostIndex .x13 16)) s)))
  rw [load_first s a b, h]
  constructor <;>
    simp (config := {decide := true}) [l, loadedPair, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

private def reducePairs (m : Arm64.Memory) (a b : Word) : Nat → Word
  | 0 => 0
  | n+1 => reducePairs m a b n |||
      (m.read64 (a + BitVec.ofNat 64 (16*n)) ^^^ m.read64 (b + BitVec.ofNat 64 (16*n))) |||
      (m.read64 (a + BitVec.ofNat 64 (16*n) + 8) ^^^ m.read64 (b + BitVec.ofNat 64 (16*n) + 8))

private structure ComparedPrefix (m : Arm64.Memory) (a b : Word) (initial out : State) (n : Nat) : Prop where
  left : out.readReg64 .x13 = a + BitVec.ofNat 64 (16*n)
  right : out.readReg64 .x14 = b + BitVec.ofNat 64 (16*n)
  acc : out.readReg64 .x15 = reducePairs m a b n
  mem : out.mem = m
  stack : out.sp = initial.sp
  pc : out.pc = initial.pc + BitVec.ofNat 64 (24*n)
  live : out.status = initial.status

private theorem compare_prefix (s : State) (a b : Word)
    (left : s.readReg64 .x13 = a) (right : s.readReg64 .x14 = b) (acc : s.readReg64 .x15 = 0)
    (leftReads : PairReads s.mem a) (rightReads : PairReads s.mem b) (n : Nat) (fits : n ≤ 6) :
    ComparedPrefix s.mem a b s (runDecoded (List.replicate n comparePair).flatten s) n := by
  induction n with
  | zero => simpa [reducePairs, runDecoded] using
      (show ComparedPrefix s.mem a b s s 0 from ⟨by simpa using left, by simpa using right, acc, rfl, rfl, by simp, rfl⟩)
  | succ n ih =>
    let mid := runDecoded (List.replicate n comparePair).flatten s
    have prev : ComparedPrefix s.mem a b s mid n := ih (by omega)
    have hi : 8*(2*n+1) = 16*n+8 := by omega
    have h₀ (p : Word) (readable : PairReads s.mem p) : s.mem.canRead (p + BitVec.ofNat 64 (16*n)) 8 = true := by
      have h := readable ⟨2*n, by omega⟩
      change s.mem.canRead (p + BitVec.ofNat 64 (8*(2*n))) 8 = true at h
      rwa [show 8*(2*n) = 16*n by omega] at h
    have h₁ (p : Word) (readable : PairReads s.mem p) :
        s.mem.canRead (p + BitVec.ofNat 64 (16*n) + 8#64) 8 = true := by
      have address : p + BitVec.ofNat 64 (16*n) + 8#64 = p + BitVec.ofNat 64 (8*(2*n+1)) := by
        change p + BitVec.ofNat 64 (16*n) + BitVec.ofNat 64 8 = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hi]
      rw [address]
      have h := readable ⟨2*n+1, by omega⟩
      exact h
    have x₀ : mid.mem.canRead (mid.readReg64 .x13) 8 = true := by
      rw [prev.mem, prev.left]
      exact h₀ a leftReads
    have x₁ : mid.mem.canRead (mid.readReg64 .x13 + 8#64) 8 = true := by
      rw [prev.mem, prev.left]
      exact h₁ a leftReads
    have y₀ : mid.mem.canRead (mid.readReg64 .x14) 8 = true := by
      rw [prev.mem, prev.right]
      exact h₀ b rightReads
    have y₁ : mid.mem.canRead (mid.readReg64 .x14 + 8#64) 8 = true := by
      rw [prev.mem, prev.right]
      exact h₁ b rightReads
    let stop := runDecoded comparePair mid
    have next : CompareStep mid stop := compare_step mid x₀ x₁ y₀ y₁
    have expanded : runDecoded (List.replicate (n+1) comparePair).flatten s = stop := by
      simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, run_append, stop, mid]
    rw [expanded]
    refine ⟨?_, ?_, ?_, next.mem.trans prev.mem, next.stack.trans prev.stack, ?_, next.live.trans prev.live⟩
    · rw [next.left, prev.left, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]; rfl
    · rw [next.right, prev.right, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]; rfl
    · rw [next.acc, prev.mem, prev.left, prev.right, prev.acc]; rfl
    · rw [next.pc, prev.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]; rfl

theorem compare_body_effect (s : State) (left right : BitVec 12)
    (leftReads : PairReads s.mem (leftAddress s left)) (rightReads : PairReads s.mem (rightAddress s right)) :
    ComparedBody s (comparedBody left right s) (leftAddress s left) (rightAddress s right) := by
  let mid := runDecoded (compareSetup left right) s
  have setup : mid.readReg64 .x13 = leftAddress s left ∧ mid.readReg64 .x14 = rightAddress s right ∧
      mid.readReg64 .x15 = 0 ∧ mid.mem = s.mem ∧ mid.sp = s.sp ∧ mid.pc = s.pc + 12 ∧
      mid.status = s.status := by
    simp (config := {decide := true}) [mid, compareSetup, leftAddress, rightAddress, addImm, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, State.readReg,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc]
  obtain ⟨a,b,z,mem,sp,pc,status⟩ := setup
  have result := compare_prefix mid (leftAddress s left) (rightAddress s right) a b z
    (by rw [mem]; exact leftReads) (by rw [mem]; exact rightReads) 6 (by decide)
  unfold comparedBody compareWords
  rw [run_append]
  refine ⟨?_, result.mem.trans mem, result.stack.trans sp, ?_, result.live.trans status⟩
  · rw [result.acc, mem]
    simp [reducePairs, readWords, xorWords, Words.orReduce, BitVec.add_assoc, BitVec.or_assoc]
  · rw [result.pc, pc, BitVec.add_assoc]; rfl

private theorem cmp_zero (s : State) :
    (execute (.addSubImm .W64 .SUBS .xzr .x15 0 false) s).pstate.z = (s.readReg64 .x15 == 0) := by
  change (Arm64.AddWithCarry64 (s.readReg64 .x15) 18446744073709551615#64 true).2.z = _
  generalize s.readReg64 .x15 = value
  have same : (1#65 + (18446744073709551615#65 + value.zeroExtend 65)).setWidth 64 = value := by
    bv_kernel
  simp [Arm64.AddWithCarry64, same]

private theorem cmp_frame (s : State) :
    let t := execute (.addSubImm .W64 .SUBS .xzr .x15 0 false) s
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.pc = s.pc + 4#64 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

structure Compared (s t : State) (left right : Word) : Prop where
  zero : t.pstate.z = pairEqual (readFp2 s.mem left).values (readFp2 s.mem right).values
  mem : t.mem = s.mem
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 160
  live : t.status = s.status

theorem compare_effect (s : State) (left right : BitVec 12)
    (leftReads : PairReads s.mem (leftAddress s left)) (rightReads : PairReads s.mem (rightAddress s right)) :
    Compared s (compared left right s) (leftAddress s left) (rightAddress s right) := by
  have scan := compare_body_effect s left right leftReads rightReads
  let mid := comparedBody left right s
  let compare : Instr := .addSubImm .W64 .SUBS .xzr .x15 0 false
  have effect : compared left right s = execute compare mid := by
    unfold compared compareFlags
    rw [run_append]
    rfl
  rw [effect]
  obtain ⟨mem,sp,live,pc⟩ := cmp_frame mid
  refine ⟨?_, mem.trans scan.mem, sp.trans scan.stack, ?_, live.trans scan.live⟩
  · rw [cmp_zero]
    rw [scan.value]
    have splitOr (x y : Word) : ((x ||| y) == 0#64) = ((x == 0#64) && (y == 0#64)) := by
      rw [Bool.eq_iff_iff,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,beq_iff_eq,BitVec.or_eq_zero_iff]
    exact (splitOr _ _).trans (congrArg₂ (· && ·) (equality_reduce _ _) (equality_reduce _ _))
  · rw [show (execute compare mid).pc = mid.pc+4#64 from pc,scan.pc, BitVec.add_assoc]
    rfl

end Crypto.BlsG2Add.ARM64
