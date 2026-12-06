import Proofs.BlsSecretKey.ARMSerial
import Proofs.Poly1305.ARM64Replay

namespace Crypto.BlsSecretKey.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.P256.ModAdd (Word)
open Crypto.P256.ModAdd.ARM64 (WriteBlock readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine routineImage fragment_replay checkStraightLine_permitted run_append)

attribute [local irreducible] ready

def image (base : Word) : Program := routineImage instructions base

theorem prefix_decodes : checkStraightLine (routineImage instructions) 0 (entryPrefix ++ [failIfZero]) = true := by
  decide +kernel

theorem accepted_decodes : checkStraightLine (routineImage instructions) 72 success = true := by
  decide +kernel

theorem rejected_decodes : checkStraightLine (routineImage instructions) 88 failure = true := by
  decide +kernel

theorem native_trace {s : State} {base : Word} (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (image base).CodeLoaded s.mem) (input : Reads s.mem (s.readReg64 .x0))
    (constant : Reads s.mem (pool s)) (literal : readLimbs s.mem (pool s) = modulusWords)
    (writable : WriteBlock s.mem (s.readReg64 .x1))
    (accepted : Bool) (test : accepted = true ↔ validKey s) :
    ∃ events, Replay (image base) s (path accepted) events (runDecoded (path accepted) s) := by
  have result := ready_state s input constant literal
  have returned := serial s input constant literal writable accepted test
  have folded : runDecoded [failIfZero] (runDecoded entryPrefix s) = decided s := by
    simp only [decided, ready]
  have endPrefix : (runDecoded (entryPrefix ++ [failIfZero]) s).status = .Running := by
    rw [run_append, folded]
    rw [decided, branch]
    exact result.status.trans live
  have entry : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨before, first⟩ := fragment_replay prefix_decodes entry loaded endPrefix
  rw [run_append, folded] at first
  have code := first.keeps_code (checkStraightLine_permitted prefix_decodes) loaded
  cases accepted
  · have target : (decided s).pc = base + BitVec.ofNat 64 88 := by simpa [pc] using returned.branchTarget
    have endPath : (runDecoded failure (decided s)).status = .Running := by
      have status := returned.live
      simp only [path, Bool.false_eq_true, if_false, run_append, folded] at status
      exact status.trans live
    obtain ⟨after, tail⟩ := fragment_replay rejected_decodes target code endPath
    refine ⟨before ++ after, ?_⟩
    simpa only [path, Bool.false_eq_true, if_false, List.append_assoc, run_append, folded] using first.append tail
  · have target : (decided s).pc = base + BitVec.ofNat 64 72 := by simpa [pc] using returned.branchTarget
    have endPath : (runDecoded success (decided s)).status = .Running := by
      have status := returned.live
      simp only [path, if_true, run_append, folded] at status
      exact status.trans live
    obtain ⟨after, tail⟩ := fragment_replay accepted_decodes target code endPath
    refine ⟨before ++ after, ?_⟩
    simpa only [path, if_true, List.append_assoc, run_append, folded] using first.append tail

end Crypto.BlsSecretKey.ARM64
