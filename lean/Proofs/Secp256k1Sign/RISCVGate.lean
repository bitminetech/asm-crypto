import Models.Secp256k1SignImage
import Proofs.Secp256k1ECDH.Code
import Proofs.Secp256k1Sign.Operand
import Proofs.P256PointLoad.RISCVCompare
import Proofs.X25519Invert.RISCV64ExponentTable
import Proofs.X25519Invert.RISCV64PublicBoundary

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations observations_append DataGrants dataGrants_append)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord single_borrow sub_lo borrow_after_sub)
open Crypto.Kzg.FrFromBytes (borrow_limbs)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def scalarWords (s : CPU) : Words :=
  ⟨s.reg 14#5, s.reg 15#5, s.reg 16#5, s.reg 17#5⟩

def wordsAt (s : CPU) (p : Addr) : Words :=
  ⟨s.mem.read64 p, s.mem.read64 (p + 8#64), s.mem.read64 (p + 16#64), s.mem.read64 (p + 24#64)⟩

private def sltu (dst lhs rhs : Reg) : Op := .core (.core (.sltu dst lhs rhs))
private def sub (dst lhs rhs : Reg) : Op := .core (.core (.core (.core (.sub dst lhs rhs))))

def span (start count : Nat) : List Op :=
  (((SignImage.RISCV64.instructions.drop start).take count).mapM ECDH.RISCV64.decodeChunk).getD []

def nonzeroGate : List Op :=
  [scalar (.or 6 14 15) 4, scalar (.or 6 6 16) 4, scalar (.or 6 6 17) 4, sltu 6 0 6]

private def compareNext (r : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 6 25 off) 4, sltu 7 r 6, sub 28 r 6,
   sltu 28 28 5, scalar (.or 5 7 28) 4]

def compareGate : List Op :=
  [scalar (.load .double 6 25 0) 4, sltu 5 14 6] ++
    compareNext 15 8 ++ compareNext 16 16 ++ compareNext 17 24

def check : List Op := compareGate ++ nonzeroGate

def branchGate : List Op :=
  [scalar (.and 5 5 6) 4, scalar (.addi 10 0 4) 2, scalar (.branch .eq 5 0 0xa54) 4]

def gate : List Op := check ++ branchGate

theorem gate_bytes : span 107 24 = gate := by decide +kernel

theorem nonce_check_bytes : span 557 21 = check := by decide +kernel

structure Prepared (s t : CPU) : Prop where
  nonzero : t.reg 6 = flagWord (limbOr (scalarWords s) != 0#64)
  below : t.reg 5 = s.reg 5
  words : scalarWords t = scalarWords s
  memory : t.mem = s.mem
  r2 : t.reg 2 = s.reg 2
  r9 : t.reg 9 = s.reg 9
  r18 : t.reg 18 = s.reg 18
  r19 : t.reg 19 = s.reg 19
  r20 : t.reg 20 = s.reg 20
  r21 : t.reg 21 = s.reg 21
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27
  pc : t.pc = s.pc + 16#64

set_option linter.unusedSimpArgs false in
theorem prepare_effect (s : CPU) : Prepared s (execute nonzeroGate s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  constructor
  all_goals
    simp (config := {decide := true})
      [nonzeroGate, execute, scalar, Crypto.Poly1305.RISCV64.scalar, sltu, sub, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, zero,
      scalarWords, limbOr, flagWord, BitVec.add_assoc, -BitVec.toNat_or]
  try simp only [← BitVec.toNat_or]
  by_cases h : (s.regs[14] ||| s.regs[15] ||| s.regs[16] ||| s.regs[17]) = 0#64
  · simp [h]
  · have positive : 0 < (s.regs[14] ||| s.regs[15] ||| s.regs[16] ||| s.regs[17]).toNat := by
      by_contra incompatible
      apply h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_zero]
      omega
    simp only [BitVec.toNat_or] at positive
    have bit : (s.regs[14] ||| s.regs[15] ||| s.regs[16] ||| s.regs[17] != 0#64) = true := bne_iff_ne.mpr h
    simp [bit, positive]

structure Compared (s t : CPU) : Prop where
  below : t.reg 5 = flagWord (subLimbs (scalarWords s) (wordsAt s (s.reg 25))).2
  words : scalarWords t = scalarWords s
  memory : t.mem = s.mem
  r2 : t.reg 2 = s.reg 2
  r9 : t.reg 9 = s.reg 9
  r18 : t.reg 18 = s.reg 18
  r19 : t.reg 19 = s.reg 19
  r20 : t.reg 20 = s.reg 20
  r21 : t.reg 21 = s.reg 21
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27
  pc : t.pc = s.pc + 68#64

set_option linter.unusedSimpArgs false in
theorem compare_effect (s : CPU) : Compared s (execute compareGate s) := by
  constructor
  all_goals
    simp (config := {decide := true})
      [compareGate, compareNext, execute, scalar, Crypto.Poly1305.RISCV64.scalar, sltu, sub, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, scalarWords, wordsAt,
      subLimbs, CPU.advance, CPU.put, CPU.reg,
      BitVec.add_assoc, -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  all_goals try simp only [single_borrow, sub_lo, borrow_after_sub, Bool.not_not]

theorem gate_mask (a b : Bool) : flagWord a &&& flagWord b = flagWord (a && b) := by
  cases a <;> cases b <;> rfl

structure Branched (s t : CPU) : Prop where
  pc : t.pc = s.pc + 6#64 + (if s.reg 5 &&& s.reg 6 = 0#64 then 0xa54#64 else 4#64)
  status : t.reg 10 = 4#64
  memory : t.mem = s.mem
  words : scalarWords t = scalarWords s
  r2 : t.reg 2 = s.reg 2
  r9 : t.reg 9 = s.reg 9
  r18 : t.reg 18 = s.reg 18
  r19 : t.reg 19 = s.reg 19
  r20 : t.reg 20 = s.reg 20
  r21 : t.reg 21 = s.reg 21
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

set_option linter.unusedSimpArgs false in
theorem branch_effect (s : CPU) : Branched s (execute branchGate s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases h : s.regs[5] &&& s.regs[6] = 0#64
  all_goals constructor
  all_goals
    simp (config := {decide := true}) [branchGate, execute, scalar, Crypto.Poly1305.RISCV64.scalar, sltu, sub, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
      CPU.reg, CPU.advance, CPU.put, zero, scalarWords, h, BitVec.add_assoc]

structure Tested (s t : CPU) : Prop where
  pc : t.pc = s.pc + (if valid (scalarWords s).value then 94#64 else 2734#64)
  status : t.reg 10 = 4#64
  memory : t.mem = s.mem
  words : scalarWords t = scalarWords s
  r2 : t.reg 2 = s.reg 2
  r9 : t.reg 9 = s.reg 9
  r18 : t.reg 18 = s.reg 18
  r19 : t.reg 19 = s.reg 19
  r20 : t.reg 20 = s.reg 20
  r21 : t.reg 21 = s.reg 21
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

theorem check_valid (s : CPU) (modulus : wordsAt s (s.reg 25) = orderWords) :
    let t := execute check s
    t.reg 5 &&& t.reg 6 = flagWord (valid (scalarWords s).value) := by
  have cmp := compare_effect s
  have nz := prepare_effect (execute compareGate s)
  simp only [check, execute, List.foldl_append] at *
  rw [nz.below, nz.nonzero, cmp.below, cmp.words, modulus, BitVec.and_comm, gate_mask, accept_limbs]

theorem test_scalar (s : CPU) (modulus : wordsAt s (s.reg 25) = orderWords) :
    Tested s (execute gate s) := by
  have cmp := compare_effect s
  have nz := prepare_effect (execute compareGate s)
  have last := branch_effect (execute check s)
  have chosen := check_valid s modulus
  simp only [gate, check, execute, List.foldl_append] at *
  constructor
  · rw [last.pc, chosen, nz.pc, cmp.pc]
    cases valid (scalarWords s).value <;> simp [flagWord, BitVec.add_assoc]
  · rw [last.status]
  · rw [last.memory, nz.memory, cmp.memory]
  · rw [last.words, nz.words, cmp.words]
  · rw [last.r2, nz.r2, cmp.r2]
  · rw [last.r9, nz.r9, cmp.r9]
  · rw [last.r18, nz.r18, cmp.r18]
  · rw [last.r19, nz.r19, cmp.r19]
  · rw [last.r20, nz.r20, cmp.r20]
  · rw [last.r21, nz.r21, cmp.r21]
  · rw [last.r23, nz.r23, cmp.r23]
  · rw [last.r24, nz.r24, cmp.r24]
  · rw [last.r25, nz.r25, cmp.r25]
  · rw [last.r26, nz.r26, cmp.r26]
  · rw [last.r27, nz.r27, cmp.r27]

theorem prepare_public {s t : CPU} (pc : s.pc = t.pc) :
    observations nonzeroGate s = observations nonzeroGate t := by
  simp (config := {decide := true}) [nonzeroGate, observations, sltu, scalar,
    Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, pc]

theorem comparison_public {s t : CPU} (pc : s.pc = t.pc) (base : s.reg 25#5 = t.reg 25#5) :
    observations compareGate s = observations compareGate t := by
  have address : s.regs[25] = t.regs[25] := base
  simp (config := {decide := true}) [compareGate, compareNext, observations, sltu, sub, scalar,
    Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, pc, address]

private theorem branch_public {s t : CPU} (pc : s.pc = t.pc) :
    observations branchGate s = observations branchGate t := by
  simp (config := {decide := true}) [branchGate, observations, scalar, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations,
    Crypto.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, pc]

theorem gate_public {s t : CPU} (pc : s.pc = t.pc) (base : s.reg 25 = t.reg 25) :
    observations gate s = observations gate t := by
  have mid : (execute compareGate s).pc = (execute compareGate t).pc := by
    rw [(compare_effect s).pc, (compare_effect t).pc, pc]
  have last : (execute nonzeroGate (execute compareGate s)).pc =
      (execute nonzeroGate (execute compareGate t)).pc := by
    rw [(prepare_effect _).pc, (prepare_effect _).pc, mid]
  have append (left right : List Op) (cpu : CPU) :
      execute (left ++ right) cpu = execute right (execute left cpu) := by
    simp only [execute, List.foldl_append]
  simp only [gate, check, observations_append, append, comparison_public pc base,
    prepare_public mid, branch_public last]

set_option linter.unusedSimpArgs false in
theorem gate_grants (s : CPU)
    (read0 : (Access.read (s.reg 25#5) .double).permitted s.mem = true)
    (read8 : (Access.read (s.reg 25#5 + 8#64) .double).permitted s.mem = true)
    (read16 : (Access.read (s.reg 25#5 + 16#64) .double).permitted s.mem = true)
    (read24 : (Access.read (s.reg 25#5 + 24#64) .double).permitted s.mem = true) :
    DataGrants gate s := by
  refine (dataGrants_append _ _ _).mpr ⟨(dataGrants_append _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · change DataGrants compareGate s
    let first := [scalar (.load .double 6 25 0) 4, sltu 5 14 6]
    let a := execute first s
    let b := execute (compareNext 15 8) a
    let d := execute (compareNext 16 16) b
    have ready (t : CPU) (r : Reg) (off : Addr)
        (allowed : (Access.read (t.reg 25#5 + off) .double).permitted t.mem = true) :
        DataGrants (compareNext r off) t := by
      refine ⟨?_, rfl, rfl, rfl, rfl, trivial⟩
      change ((Access.read (t.reg 25#5 + off) .double).permitted t.mem && true) = true
      simp only [Bool.and_true, allowed]
    have stable (t : CPU) (r : Reg) (off : Addr) :
        (execute (compareNext r off) t).reg 25#5 = t.reg 25#5 ∧ (execute (compareNext r off) t).mem = t.mem := by
      constructor <;> simp (config := {decide := true}) [compareNext, execute, scalar, sltu, sub, Op.step,
        Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]
    have aStable : a.reg 25#5 = s.reg 25#5 ∧ a.mem = s.mem := by
      constructor <;> simp (config := {decide := true}) [a, first, execute, scalar, sltu, Op.step,
        Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]
    have bStable : b.reg 25#5 = a.reg 25#5 ∧ b.mem = a.mem := stable a 15 8
    have dStable : d.reg 25#5 = b.reg 25#5 ∧ d.mem = b.mem := stable b 16 16
    have append (xs ys : List Op) (t : CPU) :
        execute (xs ++ ys) t = execute ys (execute xs t) := by simp only [execute, List.foldl_append]
    change DataGrants (((first ++ compareNext 15 8) ++ compareNext 16 16) ++ compareNext 17 24) s
    simp only [dataGrants_append, append]
    have initial : DataGrants first s := by
      refine ⟨?_, rfl, trivial⟩
      change ((Access.read (s.reg 25#5 + 0#64) .double).permitted s.mem && true) = true
      simp only [Bool.and_true, BitVec.add_zero, read0]
    exact ⟨⟨⟨initial,
      ready a 15 8 (by rw [aStable.1, aStable.2]; exact read8)⟩,
      ready b 16 16 (by rw [bStable.1, bStable.2, aStable.1, aStable.2]; exact read16)⟩,
      ready d 17 24 (by rw [dStable.1, dStable.2, bStable.1, bStable.2, aStable.1, aStable.2]; exact read24)⟩
  · exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  · exact ⟨rfl, rfl, rfl, trivial⟩

end Crypto.Secp256k1.Sign.RISCV64
