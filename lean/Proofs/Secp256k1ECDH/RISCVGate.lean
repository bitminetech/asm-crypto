import Proofs.Secp256k1ECDH.Code
import Proofs.Secp256k1PublicKey.Arithmetic
import Proofs.P256PointLoad.RISCVCompare
import Proofs.X25519Invert.RISCV64ExponentTable
import Proofs.X25519Invert.RISCV64PublicBoundary

namespace Crypto.Secp256k1.ECDH.RISCV64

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

def prepareGate : List Op :=
  [scalar (.or 10 14 15) 4, scalar (.or 10 10 16) 4, scalar (.or 10 10 17) 4,
   sltu 10 0 10, scalar (.auipc 30 0x2000#64) 4, scalar (.addi 30 30 (0x65a#64)) 4]

private def compareNext (r : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 6 30 off) 4, sltu 7 r 6, sub 28 r 6,
   sltu 28 28 11, scalar (.or 11 7 28) 4]

def compareGate : List Op :=
  [scalar (.load .double 6 30 0) 4, sltu 11 14 6] ++
    compareNext 15 8 ++ compareNext 16 16 ++ compareNext 17 24

def branchGate : List Op :=
  [scalar (.and 11 11 10) 2, scalar (.addi 10 0 4) 2, scalar (.branch .eq 11 0 310) 4]

def gate : List Op := (prepareGate ++ compareGate) ++ branchGate

theorem gate_bytes : span 109 26 = gate := by decide +kernel

structure Prepared (s t : CPU) : Prop where
  nonzero : t.reg 10 = flagWord (limbOr (scalarWords s) != 0#64)
  table : t.reg 30 = s.pc + 0x266a#64
  words : scalarWords t = scalarWords s
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  output : t.reg 18 = s.reg 18
  input : t.reg 9 = s.reg 9
  pc : t.pc = s.pc + 24#64

set_option linter.unusedSimpArgs false in
theorem prepare_effect (s : CPU) : Prepared s (execute prepareGate s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  constructor
  all_goals
    simp (config := {decide := true})
      [prepareGate, execute, scalar, Crypto.Poly1305.RISCV64.scalar, sltu, sub, Op.step, Crypto.Poly1305.RISCV64.Op.step,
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
  below : t.reg 11 = flagWord (subLimbs (scalarWords s) (wordsAt s (s.reg 30))).2
  words : scalarWords t = scalarWords s
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  output : t.reg 18 = s.reg 18
  input : t.reg 9 = s.reg 9
  nonzero : t.reg 10 = s.reg 10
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
  pc : t.pc = s.pc + 4#64 + (if s.reg 11 &&& s.reg 10 = 0#64 then 310#64 else 4#64)
  status : t.reg 10 = 4#64
  memory : t.mem = s.mem
  words : scalarWords t = scalarWords s
  stack : t.reg 2 = s.reg 2
  output : t.reg 18 = s.reg 18
  input : t.reg 9 = s.reg 9

set_option linter.unusedSimpArgs false in
theorem branch_effect (s : CPU) : Branched s (execute branchGate s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases h : s.regs[11] &&& s.regs[10] = 0#64
  all_goals constructor
  all_goals
    simp (config := {decide := true}) [branchGate, execute, scalar, Crypto.Poly1305.RISCV64.scalar, sltu, sub, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
      CPU.reg, CPU.advance, CPU.put, zero, scalarWords, h, BitVec.add_assoc]

structure Tested (s t : CPU) : Prop where
  pc : t.pc = s.pc + (if valid (scalarWords s).value then 100#64 else 406#64)
  status : t.reg 10 = 4#64
  memory : t.mem = s.mem
  words : scalarWords t = scalarWords s
  stack : t.reg 2 = s.reg 2
  output : t.reg 18 = s.reg 18
  input : t.reg 9 = s.reg 9

theorem test_scalar (s : CPU) (modulus : wordsAt s (s.pc + 0x266a#64) = orderWords) :
    Tested s (execute gate s) := by
  let p := execute prepareGate s
  let c := execute compareGate p
  have first : Prepared s p := prepare_effect s
  have second : Compared p c := compare_effect p
  have last := branch_effect c
  have table : wordsAt p (p.reg 30) = orderWords := by
    simpa only [wordsAt, first.table, first.memory] using modulus
  have chosen : c.reg 11 &&& c.reg 10 = flagWord (valid (scalarWords s).value) := by
    rw [second.below, second.nonzero,
      first.nonzero, table, first.words, BitVec.and_comm, gate_mask, accept_limbs]
  have shape : execute gate s = execute branchGate c := by
    unfold gate c p
    simp only [execute, List.foldl_append]
  rw [shape]
  refine ⟨?_, last.status, last.memory.trans (second.memory.trans first.memory),
    last.words.trans (second.words.trans first.words), last.stack.trans (second.stack.trans first.stack),
    last.output.trans (second.output.trans first.output), last.input.trans (second.input.trans first.input)⟩
  rw [last.pc, chosen, second.pc, first.pc]
  cases valid (scalarWords s).value <;> simp [flagWord, BitVec.add_assoc]

private theorem prepare_public {s t : CPU} (pc : s.pc = t.pc) :
    observations prepareGate s = observations prepareGate t := by
  simp (config := {decide := true}) [prepareGate, observations, sltu, scalar,
    Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, pc]

private theorem comparison_public {s t : CPU} (pc : s.pc = t.pc) (base : s.reg 30#5 = t.reg 30#5) :
    observations compareGate s = observations compareGate t := by
  have address : s.regs[30] = t.regs[30] := base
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

theorem gate_public {s t : CPU} (pc : s.pc = t.pc) : observations gate s = observations gate t := by
  have prepS := prepare_effect s
  have prepT := prepare_effect t
  have midPC : (execute prepareGate s).pc = (execute prepareGate t).pc := by rw [prepS.pc, prepT.pc, pc]
  have table : (execute prepareGate s).reg 30 = (execute prepareGate t).reg 30 := by rw [prepS.table, prepT.table, pc]
  have compS := compare_effect (execute prepareGate s)
  have compT := compare_effect (execute prepareGate t)
  have endPC : (execute compareGate (execute prepareGate s)).pc =
      (execute compareGate (execute prepareGate t)).pc := by rw [compS.pc, compT.pc, midPC]
  have append (left right : List Op) (cpu : CPU) :
      execute (left ++ right) cpu = execute right (execute left cpu) := by
    simp only [execute, List.foldl_append]
  rw [gate, observations_append, observations_append, observations_append, observations_append, append, append,
    prepare_public pc, comparison_public midPC table, branch_public endPC]

set_option linter.unusedSimpArgs false in
theorem gate_grants (s : CPU)
    (read0 : (Access.read (s.pc + 0x266a#64) .double).permitted s.mem = true)
    (read8 : (Access.read (s.pc + 0x266a#64 + 8#64) .double).permitted s.mem = true)
    (read16 : (Access.read (s.pc + 0x266a#64 + 16#64) .double).permitted s.mem = true)
    (read24 : (Access.read (s.pc + 0x266a#64 + 24#64) .double).permitted s.mem = true) :
    DataGrants gate s := by
  let p := execute prepareGate s
  have start : Prepared s p := prepare_effect s
  have address : p.reg 30#5 = s.pc + 0x266a#64 := start.table
  have read0' : (Access.read (p.reg 30#5) .double).permitted p.mem = true := by
    rw [address, start.memory]; exact read0
  have read8' : (Access.read (p.reg 30#5 + 8#64) .double).permitted p.mem = true := by
    rw [address, start.memory]; exact read8
  have read16' : (Access.read (p.reg 30#5 + 16#64) .double).permitted p.mem = true := by
    rw [address, start.memory]; exact read16
  have read24' : (Access.read (p.reg 30#5 + 24#64) .double).permitted p.mem = true := by
    rw [address, start.memory]; exact read24
  refine (dataGrants_append _ _ _).mpr ⟨(dataGrants_append _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · change DataGrants compareGate p
    let first := [scalar (.load .double 6 30 0) 4, sltu 11 14 6]
    let a := execute first p
    let b := execute (compareNext 15 8) a
    let d := execute (compareNext 16 16) b
    have ready (t : CPU) (r : Reg) (off : Addr)
        (allowed : (Access.read (t.reg 30#5 + off) .double).permitted t.mem = true) :
        DataGrants (compareNext r off) t := by
      refine ⟨?_, rfl, rfl, rfl, rfl, trivial⟩
      change ((Access.read (t.reg 30#5 + off) .double).permitted t.mem && true) = true
      simp only [Bool.and_true, allowed]
    have stable (t : CPU) (r : Reg) (off : Addr) :
        (execute (compareNext r off) t).reg 30#5 = t.reg 30#5 ∧ (execute (compareNext r off) t).mem = t.mem := by
      constructor <;> simp (config := {decide := true}) [compareNext, execute, scalar, sltu, sub, Op.step,
        Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]
    have aStable : a.reg 30#5 = p.reg 30#5 ∧ a.mem = p.mem := by
      constructor <;> simp (config := {decide := true}) [a, first, execute, scalar, sltu, Op.step,
        Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]
    have bStable : b.reg 30#5 = a.reg 30#5 ∧ b.mem = a.mem := stable a 15 8
    have dStable : d.reg 30#5 = b.reg 30#5 ∧ d.mem = b.mem := stable b 16 16
    have append (xs ys : List Op) (t : CPU) :
        execute (xs ++ ys) t = execute ys (execute xs t) := by simp only [execute, List.foldl_append]
    change DataGrants (((first ++ compareNext 15 8) ++ compareNext 16 16) ++ compareNext 17 24) p
    simp only [dataGrants_append, append]
    have initial : DataGrants first p := by
      refine ⟨?_, rfl, trivial⟩
      change ((Access.read (p.reg 30#5 + 0#64) .double).permitted p.mem && true) = true
      simp only [Bool.and_true, BitVec.add_zero, read0']
    exact ⟨⟨⟨initial,
      ready a 15 8 (by rw [aStable.1, aStable.2]; exact read8')⟩,
      ready b 16 16 (by rw [bStable.1, bStable.2, aStable.1, aStable.2]; exact read16')⟩,
      ready d 17 24 (by rw [dStable.1, dStable.2, bStable.1, bStable.2, aStable.1, aStable.2]; exact read24')⟩
  · exact ⟨rfl, rfl, rfl, trivial⟩

theorem gate_outcome_public {s t : CPU} (pc : s.pc = t.pc)
    (tableS : wordsAt s (s.pc + 0x266a#64) = orderWords) (tableT : wordsAt t (t.pc + 0x266a#64) = orderWords)
    (same : valid (scalarWords s).value = valid (scalarWords t).value) :
    observations gate s = observations gate t ∧ (execute gate s).pc = (execute gate t).pc := by
  refine ⟨gate_public pc, ?_⟩
  rw [(test_scalar s tableS).pc, (test_scalar t tableT).pc, pc, same]

end Crypto.Secp256k1.ECDH.RISCV64
