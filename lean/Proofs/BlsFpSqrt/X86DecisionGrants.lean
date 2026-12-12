import Proofs.BlsFpSqrt.X86Squared
import Proofs.KzgFrInverse.X86CopySupport

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted data_grants_append localAccesses loadWord load_word_effect)
open Crypto.Kzg.FrInverse.X86_64 (data_pair_grants)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (byteView byteView_read64 Event)
open Crypto.Poly1305.X86_64 (execute_append)

private theorem two_load_grants {a : Authority} (s : Cpu) (live : s.ms = none)
    (left : DataPermitted a ⟨false, s.regs.get .rcx, 8⟩)
    (right : DataPermitted a ⟨false, s.regs.get .rdx, 8⟩) :
    DataGrants a compareWord s := by
  have first : localAccesses s (loadWord .r8 .rcx 0 3) = some [⟨false, s.regs.get .rcx, 8⟩] := by
    simp [loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]
  have second : localAccesses (step (loadWord .r8 .rcx 0 3) s) xorRight =
      some [⟨false, s.regs.get .rdx, 8⟩] := by
    rw [load_word_effect _ _ _ _ _ live]
    simp (config := {decide := true}) [xorRight, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
      fromReg, Cpu.setReg, Cpu.setRip, Regs.get_set_ne, Value.writeView_q]
  exact ⟨data_pair_grants first left, data_pair_grants second right,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem scan_data {a : Authority} (n : Nat) (s : Cpu) (live : s.ms = none)
    (left : ∀ i < n, DataPermitted a ⟨false, s.regs.get .rcx + BitVec.ofNat 64 (8 * i), 8⟩)
    (right : ∀ i < n, DataPermitted a ⟨false, s.regs.get .rdx + BitVec.ofNat 64 (8 * i), 8⟩) :
    DataGrants a (repetitions n) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [repetitions, data_grants_append]
    have walked := scan n s live
    refine ⟨ih (fun i yes => left i (Nat.lt_succ_of_lt yes))
      (fun i yes => right i (Nat.lt_succ_of_lt yes)), ?_⟩
    apply two_load_grants _ (walked.live.trans live)
    · rw [walked.left]; exact left n (Nat.lt_succ_self _)
    · rw [walked.right]; exact right n (Nat.lt_succ_self _)

def decisionProgram : List Instr := compareSetup ++ (repetitions 6 ++ [compareTest, reject])

theorem decision_grants {base : Val} {c : Invocation base} {s t : Cpu} (value : Squared c s t) :
    DataGrants c.authority decisionProgram t := by
  unfold decisionProgram
  rw [data_grants_append]
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_⟩
  rw [data_grants_append]
  have start := compare_start t value.live
  refine ⟨scan_data 6 _ start.live ?_ ?_, ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩⟩
  · intro i fits
    have address : (compareStart t).regs.get .rcx = (squareArea c.cpu).base := by
      rw [start.left, value.stack, square_address]
    change DataPermitted c.authority ⟨false, (compareStart t).regs.get .rcx + BitVec.ofNat 64 (8 * i), 8⟩
    rw [address]
    exact Crypto.BlsFpPow.X86_64.word_access _ _ false _
      (regionSlice_valid _ _ _ c.frame_valid (by change 992 + 48 ≤ 1096; decide))
      (by change 8 * i + 8 ≤ 48; omega)
      (fun p h => c.stackRead p (regionSlice_inside _ _ _ c.frame_valid (by change 992 + 48 ≤ 1096; decide) p h))
  · intro i fits
    change DataPermitted c.authority ⟨false, (compareStart t).regs.get .rdx + BitVec.ofNat 64 (8 * i), 8⟩
    rw [start.right, value.savedInput]
    exact Crypto.BlsFpPow.X86_64.word_access _ _ false _ c.input.extent
      (by change 8 * i + 8 ≤ 48; omega) c.input.read

theorem byte_read_words (m : Mem) (p : Val) :
    Crypto.BlsFpNeg.ARM64.readWords (byteView m) p = readLimbs m p := by
  simp [Crypto.BlsFpNeg.ARM64.readWords, readLimbs, byteView_read64]

theorem decision_value {base : Val} {c : Invocation base} {s t : Cpu} (value : Squared c s t) :
    equalLimbs t = accepted c.cpu := by
  unfold equalLimbs accepted
  simp only [byte_read_words, value.stack, value.savedInput, ← square_address]
  have inputSame : readLimbs t.mem (inputArea c.cpu).base = readLimbs c.cpu.mem (inputArea c.cpu).base := by
    apply limbs_kept _ _ _ c.input.extent (by change 48 ≤ 48; decide)
    intro p h
    exact value.unchanged p (fun put => c.stackInput p ⟨put, h⟩)
  rw [value.value, inputSame, ← inputValue, reference_of_candidate _ c.inputReduced]
  change (squareValue c.cpu == inputValue c.cpu) =
    (if squareValue c.cpu = inputValue c.cpu then some (candidateValue c.cpu) else none).isSome
  by_cases correct : squareValue c.cpu = inputValue c.cpu <;> simp [correct]

theorem decision_exact {base : Val} {c : Invocation base} {s t : Cpu} (value : Squared c s t)
    (code : Crypto.X86_64.FieldReplay.loaded x86Instructions base t) :
    WrapperReplay base c.authority t (Crypto.X25519.Mul.X86_64.publicEvents decisionProgram t) (chosen t)
      ∧ Decided t (chosen t) := by
  have canonical : canonical (t.rip + 229#64) = true := by
    rw [value.pc, BitVec.add_assoc]
    exact c.canonicalFailure
  have outcome := decide_words t value.live canonical
  have actual : execute decisionProgram t = chosen t := chosen_code t
  have last : (execute decisionProgram t).ms = none := actual.symm ▸ outcome.live
  have walk := replay_fragment_events spans_checked.2.2.1 value.pc code (c.codeRights .sqrt)
    (decision_grants value) last
  exact ⟨actual ▸ walk, outcome⟩

theorem decision_replay {base : Val} {c : Invocation base} {s t : Cpu} (value : Squared c s t)
    (code : Crypto.X86_64.FieldReplay.loaded x86Instructions base t) :
    ∃ events, WrapperReplay base c.authority t events (chosen t) ∧ Decided t (chosen t) :=
  ⟨_, decision_exact value code⟩

end Crypto.BlsFpSqrt.X86_64
