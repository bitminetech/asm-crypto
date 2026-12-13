import Proofs.BlsFp2MulStandard.ARMTrace
import Proofs.Poly1305.ARM64Scheduling

namespace Crypto.BlsFp2MulStandard.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine decodeAt checkStraightLine_permitted localInstruction
  local_running_before local_codeLoaded linear_pc)

private theorem routine_fetch {base : Word} {s : Arm64.State} {off : Nat} {i : Arm64.Instr}
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (fit : off < 2 ^ 64) (decoded : decodeAt image off = some i) :
    (image base).fetch s.pc = some i := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  change ((image base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rw [relative]
  exact decoded

private theorem earlier_running (code : List Arm64.Instr) (s : Arm64.State)
    (allowed : code.all localInstruction = true) (done : (runDecoded code s).status = .Running) :
    s.status = .Running := by
  induction code generalizing s with
  | nil => exact done
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact local_running_before i allowed.1 s (ih (execute i s) allowed.2 done)

theorem flat_replay {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine image off code = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (image base).CodeLoaded s.mem) (done : (runDecoded code s).status = .Running) :
    ∃ events, Replay (image base) s code events (runDecoded code s) := by
  induction code generalizing s off with
  | nil => exact ⟨[], .nil s done⟩
  | cons i tail ih =>
    simp only [checkStraightLine, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, fit⟩, permitted⟩, linear⟩, rest⟩ := checked
    let next := execute i s
    have live := earlier_running tail next (checkStraightLine_permitted rest) done
    have site := routine_fetch pc fit decoded
    have fetched := loaded_fetch_of_fetch loaded site
    have before := local_running_before i permitted s live
    cases tail with
    | nil => exact ⟨_, .step before site fetched (.nil next live)⟩
    | cons j tail =>
      have moved := linear_pc i (by simpa using linear) s live
      change next.pc = _ at moved
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      obtain ⟨events, seen⟩ := ih rest moved (local_codeLoaded i permitted s loaded) done
      exact ⟨_, .step before site fetched seen⟩

theorem allowedCode : code.all localInstruction = true := checkStraightLine_permitted image_decodes

theorem path_of_running {base : Word} {s : Arm64.State}
    (pc : s.pc = base) (loaded : (image base).CodeLoaded s.mem)
    (running : (runDecoded code s).status = .Running) :
    ∃ events, Replay (image base) s code events (runDecoded code s) := by
  exact flat_replay image_decodes (by simpa using pc) loaded running

end Crypto.BlsFp2MulStandard.ARM64
