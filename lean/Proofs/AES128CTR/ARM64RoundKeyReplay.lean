import Proofs.AES128CTR.ARM64RoundKey
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

def RoundKeySite.routine : RoundKeySite → CtrRoutine
  | .initial => .encrypt
  | .round => .mix

def RoundKeySite.offset : RoundKeySite → Nat
  | .initial => 0x34
  | .round => 0x12c

def RoundKeySite.publicRegisters : RoundKeySite → List (BitVec 5)
  | .initial => [9#5, 19#5, 20#5]
  | .round => [0#5, 1#5, 10#5, 30#5]

def roundKeyStepEvents (site : RoundKeySite) (s : Arm64.State) :=
  decodedEvents (roundKeyBody site ++ roundKeyControl site) s

def roundKeyEvents (site : RoundKeySite) (s : Arm64.State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => roundKeyEvents site s n ++ roundKeyStepEvents site (applyRoundKey site s n)

theorem round_key_event_count (site : RoundKeySite) (s : Arm64.State) (n : Nat) :
    (roundKeyEvents site s n).length = 7 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [roundKeyEvents, List.length_append, roundKeyStepEvents, decodedEvents_length, ih, Nat.mul_succ]
    cases site <;> rfl

set_option maxRecDepth 8192 in
theorem round_key_replay_bound (site : RoundKeySite) :
    checkStraightLine (routineImage site.routine.bytes) site.offset
      (roundKeyBody site ++ roundKeyControl site) = true := by
  cases site <;> decide +kernel

private theorem run_key_step_decode (site : RoundKeySite) (s : Arm64.State) :
    runDecoded (roundKeyBody site ++ roundKeyControl site) s = runRoundKeyStep site s := by
  have split (a b : List Arm64.Instr) (s : Arm64.State) :
      runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
    induction a generalizing s with
    | nil => rfl
    | cons i tail ih => exact ih (Arm64.execInstWithSvc Arm64.noSyscalls i s)
  exact split _ _ _

attribute [local irreducible] runDecoded runRoundKeyStep

private theorem round_key_step_observed (base : BitVec 64) (site : RoundKeySite) (s : Arm64.State) (i : Fin 8)
    (pc : s.pc = site.routine.address base + BitVec.ofNat 64 site.offset) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) (index : roundKeyOffset site s = BitVec.ofNat 64 (8 * i.val))
    (data : s.mem.canRead (stateAddress site s) 8 = true)
    (key : s.mem.canRead (roundKeyAddress site s) 8 = true)
    (write : s.mem.canWrite (stateAddress site s) 8 = true) :
    CtrNativeRun base s (roundKeyStepEvents site s) (runRoundKeyStep site s) := by
  have running : (runDecoded (roundKeyBody site ++ roundKeyControl site) s).status = .Running := by
    rw [run_key_step_decode, (round_key_step_effect site s i index data key write).2.2.2.2.2.1]
    exact live
  have replay := native_observed_fragment (routine := site.routine) (round_key_replay_bound site) pc loaded running
  rw [run_key_step_decode] at replay
  exact replay

theorem apply_round_key_observed (base : BitVec 64) (site : RoundKeySite) (s : Arm64.State) (n : Nat)
    (bound : n ≤ 8) (pc : s.pc = site.routine.address base + BitVec.ofNat 64 site.offset)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem)
    (zero : roundKeyOffset site s = 0#64) (access : RoundKeyAccess site s) :
    CtrNativeRun base s (roundKeyEvents site s n) (applyRoundKey site s n) := by
  induction n with
  | zero => exact .nil _ live
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    let prior := applyRoundKey site s n
    have replay := ih (by omega)
    obtain ⟨_, idx, dataBase, keyBase, _, status, _, cursor⟩ := apply_round_key_effect site s n (by omega) zero access
    have location : prior.pc = site.routine.address base + BitVec.ofNat 64 site.offset := by
      rw [cursor, if_neg (by omega : n ≠ 8)]
      exact pc
    have dest : stateAddress site prior = roundKeyStateBase site s + BitVec.ofNat 64 (8 * i.val) := by
      rw [round_key_state_address, dataBase, idx]
    have source : roundKeyAddress site prior = roundKeyBase site s + BitVec.ofNat 64 (8 * i.val) := by
      rw [round_key_address, keyBase, idx]
    have readData : prior.mem.canRead (stateAddress site prior) 8 = true := by
      rw [dest]
      exact replay.keeps_read _ _ (access.stateRead i)
    have readKey : prior.mem.canRead (roundKeyAddress site prior) 8 = true := by
      rw [source]
      exact replay.keeps_read _ _ (access.keyRead i)
    have write : prior.mem.canWrite (stateAddress site prior) 8 = true := by
      rw [dest, replay.keeps_write]
      exact access.stateWrite i
    have last := round_key_step_observed base site prior i location (status.trans live)
      (replay.keeps_code loaded) idx readData readKey write
    exact replay.append last

theorem apply_round_key_replay (base : BitVec 64) (site : RoundKeySite) (s : Arm64.State) (n : Nat)
    (bound : n ≤ 8) (pc : s.pc = site.routine.address base + BitVec.ofNat 64 site.offset)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem)
    (zero : roundKeyOffset site s = 0#64) (access : RoundKeyAccess site s) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (applyRoundKey site s n) :=
  ⟨roundKeyEvents site s n, apply_round_key_observed base site s n bound pc live loaded zero access⟩

set_option maxRecDepth 8192 in
private theorem round_key_step_public {base : BitVec 64} (site : RoundKeySite) {s t : Arm64.State}
    (same : PublicRegisters site.publicRegisters s t)
    (pc : s.pc = site.routine.address base + BitVec.ofNat 64 site.offset)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem)
    (liveS : (runRoundKeyStep site s).status = .Running) (liveT : (runRoundKeyStep site t).status = .Running) :
    roundKeyStepEvents site s = roundKeyStepEvents site t ∧
      PublicRegisters site.publicRegisters (runRoundKeyStep site s) (runRoundKeyStep site t) := by
  have checked : checkPublicFragment site.publicRegisters (roundKeyBody site ++ roundKeyControl site) = true := by
    cases site <;> decide +kernel
  have flags : needsFlags (roundKeyBody site ++ roundKeyControl site) = false := by
    cases site <;> decide +kernel
  have result := observed_fragment_public (routine := site.routine) (round_key_replay_bound site)
    checked flags same pc codeS codeT (run_key_step_decode site s ▸ liveS) (run_key_step_decode site t ▸ liveT)
  rw [run_key_step_decode, run_key_step_decode] at result
  exact result

set_option maxRecDepth 8192 in
theorem round_key_public_trace {base : BitVec 64} (site : RoundKeySite) {s t : Arm64.State} (n : Nat)
    (bound : n ≤ 8) (same : PublicRegisters site.publicRegisters s t)
    (pc : s.pc = site.routine.address base + BitVec.ofNat 64 site.offset)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem)
    (zeroS : roundKeyOffset site s = 0#64) (zeroT : roundKeyOffset site t = 0#64)
    (accessS : RoundKeyAccess site s) (accessT : RoundKeyAccess site t) :
    roundKeyEvents site s n = roundKeyEvents site t n ∧
      PublicRegisters site.publicRegisters (applyRoundKey site s n) (applyRoundKey site t n) := by
  induction n with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    let prior := applyRoundKey site s n
    let other := applyRoundKey site t n
    obtain ⟨head, ready⟩ := ih (by omega)
    have runS := apply_round_key_observed base site s n (by omega) pc liveS codeS zeroS accessS
    have runT := apply_round_key_observed base site t n (by omega) (same.pc.symm.trans pc) liveT codeT zeroT accessT
    have cursor := (apply_round_key_effect site s n (by omega) zeroS accessS).2.2.2.2.2.2.2
    have location : prior.pc = site.routine.address base + BitVec.ofNat 64 site.offset := by
      rw [cursor, if_neg (by omega : n ≠ 8)]; exact pc
    have finishS : (runRoundKeyStep site prior).status = .Running :=
      (apply_round_key_effect site s (n + 1) bound zeroS accessS).2.2.2.2.2.1.trans liveS
    have finishT : (runRoundKeyStep site other).status = .Running :=
      (apply_round_key_effect site t (n + 1) bound zeroT accessT).2.2.2.2.2.1.trans liveT
    obtain ⟨tail, output⟩ := round_key_step_public site ready location (runS.keeps_code codeS) (runT.keeps_code codeT) finishS finishT
    exact ⟨congrArg₂ List.append head tail, output⟩

end Crypto.AES128CTR.ARM64
