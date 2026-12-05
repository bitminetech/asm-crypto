import Proofs.KzgRootsOfUnity.RISCVLiteral
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Kzg.FrInverse.RISCV64 (frame framed frame_effect)

theorem run_append (code rest : List Op) (s : CPU) : runCode (code ++ rest) s = runCode rest (runCode code s) := by
  exact List.foldl_append

private theorem lifted_run (ops : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    runCode (ops.map Op.core) s = Crypto.Kzg.FrInverse.RISCV64.run ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact ih (op.step s)

def logStart (s : CPU) := runCode (enter ++ logInit) s

private theorem log_setup_effect (s : CPU) :
    runCode ([move 9 10, move 18 11] ++ logInit) s =
      (((((s.put 9 (s.reg 10)).put 18 (s.reg 11)).put 5 0#64).put 6 (s.reg 11)).advance 8) := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, logInit, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    zero, reg_zero]
  simp [CPU.advance, CPU.put, BitVec.add_assoc]

theorem entered_log_effect (s : CPU) :
    logStart s =
      (((((framed 64 s).put 9 (s.reg 10)).put 18 (s.reg 11)).put 5 0#64).put 6 (s.reg 11)).advance 8 := by
  rw [logStart, enter, List.append_assoc, run_append, lifted_run, frame_effect, log_setup_effect]
  have arg0 : (framed 64 s).reg 10#5 = s.reg 10#5 :=
    (congrArg (fun t : CPU => t.reg 10#5) ((Crypto.Kzg.FrInverse.RISCV64.entered_frame_matches s).2)).trans
      (Crypto.HMACSHA256.RISCV64.enteredFrame_reg .entry s _ (by decide))
  have arg1 : (framed 64 s).reg 11#5 = s.reg 11#5 :=
    (congrArg (fun t : CPU => t.reg 11#5) ((Crypto.Kzg.FrInverse.RISCV64.entered_frame_matches s).2)).trans
      (Crypto.HMACSHA256.RISCV64.enteredFrame_reg .entry s _ (by decide))
  have a0 : (framed 64 s).reg 10 = s.reg 10 := arg0
  have a1 : (framed 64 s).reg 11 = s.reg 11 := arg1
  rw [a0, a1]

def logEvents (base : Addr) : Nat → List (List Access)
  | 0 => [[.fetch (base + 0x24#64) 4], [.fetch (base + 0x28#64) 4]]
  | k + 1 => [[.fetch (base + 0x24#64) 4], [.fetch (base + 0x28#64) 4],
     [.fetch (base + 0x2c#64) 2], [.fetch (base + 0x2e#64) 2]] ++ logEvents base k

theorem log_test_events {s : CPU} {base : Addr} (pc : s.pc = base + 0x24#64) :
    observations logTest s = logEvents base 0 := by
  change [[Access.fetch s.pc 4], [.fetch (s.pc + 4#64) 4]] = _
  rw [pc, BitVec.add_assoc]
  rfl

theorem log_repeat_events {s : CPU} {base : Addr} (pc : s.pc = base + 0x2c#64) :
    observations logRepeat s = [[.fetch (base + 0x2c#64) 2], [.fetch (base + 0x2e#64) 2]] := by
  change [[Access.fetch s.pc 2], [.fetch (s.pc + 2#64) 2]] = _
  rw [pc, BitVec.add_assoc]
  rfl

theorem log_loop {base : Addr} (s : CPU) (k count : Nat) (bound : count + k ≤ 32)
    (power : s.reg 6#5 = BitVec.ofNat 64 (2 ^ k)) (index : s.reg 5#5 = BitVec.ofNat 64 count)
    (location : s.pc = base + 0x24#64) (code : LinkedCodeLoaded base s.mem)
    (access : CodeGrants Routine.roots.bytes (Routine.roots.address base) s) :
    ∃ t events, events.length = 4 * k + 2 ∧ LinkedReplay base s events t ∧ LogResult s t (count + k) ∧
      events = logEvents base k := by
  induction k generalizing s count with
  | zero =>
    have first : LinkedReplay base s (observations logTest s) (runCode logTest s) :=
      fragment_replay fragment_starts.2.1 location code access (by exact ⟨rfl, rfl, trivial⟩)
    exact ⟨_, _, rfl, first, zero_round s count power index, log_test_events location⟩
  | succ k ih =>
    let tested := runCode logTest s
    let next := runCode logRepeat tested
    have step : LogRound s next k count := positive_round s k count (by omega) power index
    have testPc : tested.pc = base + 0x2c#64 := by
      rw [step.testPc, location, BitVec.add_assoc]
      rfl
    have nextPc : next.pc = base + 0x24#64 := step.pc.trans location
    have first : LinkedReplay base s (observations logTest s) tested :=
      fragment_replay fragment_starts.2.1 location code access (by exact ⟨rfl, rfl, trivial⟩)
    have second : LinkedReplay base tested (observations logRepeat tested) next :=
      fragment_replay fragment_starts.2.2.1 testPc (first.keeps_code code) (first.keep_fetch access)
        (by exact ⟨rfl, rfl, trivial⟩)
    have begin := first.append second
    obtain ⟨t, events, length, tail, result, uniform⟩ := ih next (count + 1) (by omega)
      step.remaining step.index nextPc (begin.keeps_code code) (begin.keep_fetch access)
    have answer : count + 1 + k = count + (k + 1) := by omega
    refine ⟨t, _, ?_, begin.append tail, ?_, ?_⟩
    · simp only [List.length_append, length]
      have testLength : (observations logTest s).length = 2 := rfl
      have repeatLength : (observations logRepeat tested).length = 2 := rfl
      omega
    · exact ⟨result.index.trans (congrArg (BitVec.ofNat 64) answer), result.ended,
      result.pc.trans (congrArg (· + 12#64) step.pc), result.memory.trans step.memory,
      fun r nr5 nr6 => (result.kept r nr5 nr6).trans (step.kept r nr5 nr6)⟩
    · rw [List.append_assoc, log_test_events location, log_repeat_events testPc, uniform]
      rfl

end Crypto.Kzg.RootsOfUnity.RISCV64
