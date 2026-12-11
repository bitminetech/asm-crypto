import Proofs.Ed25519FePow.ARM64Branch

namespace Crypto.Ed25519.FePow.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta instructionObservation loaded_fetch_of_fetch)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.X25519.Invert.ARM64 (variableShift variableShift_memory shift_effect)
open Crypto.Poly1305.ARM64
  (Replay checkStraightLine decodeAt fragment_replay localInstruction checkStraightLine_permitted)

private theorem powerProbe_exact :
    checkStraightLine powerProgram 88 powerProbeLoad = true ∧
      decodeAt powerProgram 96 = some variableShift ∧
      decodeAt powerProgram 100 = some skipProduct := by decide +kernel

private theorem power_fetch (base : BitVec 64) (s : Arm64.State) (offset : Nat) (op : Arm64.Instr)
    (fits : offset < 2^64) (site : s.pc = base + BitVec.ofNat 64 offset)
    (decoded : decodeAt powerProgram offset = some op) :
    (powerProgram base).fetch s.pc = some op := by
  have here : (s.pc - base).toNat = offset := by rw [site, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change ((powerProgram base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rw [here]
  exact decoded

private theorem shift_control (s : Arm64.State) :
    (execute variableShift s).pc = s.pc + 4#64 ∧ (execute variableShift s).status = s.status := by
  rw [shift_effect]
  exact ⟨rfl, rfl⟩

private theorem branch_awake (s : Arm64.State) : (execute skipProduct s).status = s.status := by
  rw [skip_effect]
  split <;> rfl

structure PowerProbeExecution (base : BitVec 64) (s : Arm64.State) : Prop where
  load : ∃ events, Replay (powerProgram base) s powerProbeLoad events (powerLoaded s)
  shift : Replay (powerProgram base) (powerLoaded s) [variableShift]
    [instructionObservation variableShift (powerLoaded s)] (powerShifted s)
  branch : Replay (powerProgram base) (powerShifted s) [skipProduct]
    [instructionObservation skipProduct (powerShifted s)] (powerChosen s)

set_option maxRecDepth 8192 in
theorem powerProbe_replays (base : BitVec 64) (s : Arm64.State) (i : Fin 255) (e : Nat) (ready : ProbeInput i e s)
    (pc : s.pc = base + 88#64) (text : (powerProgram base).CodeLoaded s.mem)
    (awake : s.status = .Running) : PowerProbeExecution base s := by
  have first := probe_load s i e ready
  have loadLive := first.status.trans awake
  have afterLoad : (powerLoaded s).pc = base + 96#64 := by rw [first.position, pc, BitVec.add_assoc]; rfl
  have shiftFetched := power_fetch base (powerLoaded s) 96 variableShift (by decide) afterLoad powerProbe_exact.2.1
  have sourceText : (powerProgram base).CodeLoaded (powerLoaded s).mem := first.memory.symm ▸ text
  have shifted := shift_control (powerLoaded s)
  have afterShift : (powerShifted s).pc = base + 100#64 := by
    rw [show (powerShifted s).pc = _ from shifted.1, afterLoad, BitVec.add_assoc]
    rfl
  have branchFetched := power_fetch base (powerShifted s) 100 skipProduct (by decide) afterShift powerProbe_exact.2.2
  have shiftText : (powerProgram base).CodeLoaded (powerShifted s).mem :=
    (variableShift_memory (powerLoaded s)).symm ▸ sourceText
  have shiftLive : (powerShifted s).status = .Running := shifted.2.trans loadLive
  exact ⟨fragment_replay powerProbe_exact.1 pc text loadLive,
    .step loadLive shiftFetched (loaded_fetch_of_fetch sourceText shiftFetched) (.nil _ shiftLive),
    .step shiftLive branchFetched (loaded_fetch_of_fetch shiftText branchFetched)
      (.nil _ ((branch_awake (powerShifted s)).trans shiftLive))⟩

def PowerPath (base : BitVec 64) (s out : Arm64.State) : Prop :=
  ∃ code events, Replay (powerProgram base) s code events out ∧ code.all localInstruction = true

theorem PowerPath.fragment {base : BitVec 64} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (decoded : checkStraightLine powerProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (powerProgram base).CodeLoaded s.mem)
    (ready : (runDecoded code s).status = .Running) : PowerPath base s (runDecoded code s) := by
  obtain ⟨ev, ran⟩ := fragment_replay decoded pc loaded ready
  exact ⟨code, ev, ran, checkStraightLine_permitted decoded⟩

theorem PowerPath.trans {base : BitVec 64} {s mid out : Arm64.State}
    (first : PowerPath base s mid) (last : PowerPath base mid out) : PowerPath base s out := by
  obtain ⟨a, e, left, aa⟩ := first
  obtain ⟨b, f, right, ba⟩ := last
  exact ⟨a ++ b, e ++ f, left.append right, by simp [aa, ba]⟩

theorem PowerPath.keepCode {base : BitVec 64} {s out : Arm64.State}
    (path : PowerPath base s out) (code : (powerProgram base).CodeLoaded s.mem) :
    (powerProgram base).CodeLoaded out.mem := by
  obtain ⟨_, _, ran, forms⟩ := path
  exact ran.keeps_code forms code

end Crypto.Ed25519.FePow.ARM64
