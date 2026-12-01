import Proofs.Poly1305.ARM64Init
import Proofs.Poly1305.ARM64Local
import Proofs.ChaCha20.ARM64Replay

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

def routineImage (bytes : List (Array UInt8)) (base : Word) : Arm64.Program :=
  Crypto.HMACSHA256.ARM64.programAt ⟨0, bytes.foldl (· ++ ·) #[]⟩ base

abbrev initImage := routineImage initInstructions

def decodeAt (image : Word → Arm64.Program) (offset : Nat) : Option Arm64.Instr :=
  ((image 0#64).readWordOff offset).bind Arm64.decode

def checkStraightLine (image : Word → Arm64.Program) : Nat → List Arm64.Instr → Bool
  | _, [] => true
  | off, i :: tail =>
      decide (decodeAt image off = some i ∧ off < 2 ^ 64) && localInstruction i &&
        (tail.isEmpty || sequential i) && checkStraightLine image (off + 4) tail

theorem checkStraightLine_permitted {image : Word → Arm64.Program} {off : Nat}
    {code : List Arm64.Instr} (checked : checkStraightLine image off code = true) :
    code.all localInstruction = true := by
  induction code generalizing off with
  | nil => rfl
  | cons i tail ih =>
    simp only [checkStraightLine, Bool.and_eq_true] at checked
    simp [checked.1.1.2, ih checked.2]

theorem init_image_checked : checkStraightLine initImage 0 initProgram = true := by
  decide +kernel

inductive Replay (image : Arm64.Program) :
    Arm64.State → List Arm64.Instr → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) (running : s.status = .Running) : Replay image s [] [] s
  | step {s out : Arm64.State} {head : Arm64.Instr} {tail : List Arm64.Instr}
      {observed : List InstructionObservation}
      (running : s.status = .Running) (declared : image.fetch s.pc = some head) (fetched : image.fetchMem s.mem s.pc = some head)
      (later : Replay image (execute head s) tail observed out) :
      Replay image s (head :: tail) (instructionObservation head s :: observed) out

theorem Replay.running {image : Arm64.Program} {s out : Arm64.State} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (run : Replay image s code obs out) : s.status = .Running := by
  cases run with
  | nil _ running => exact running
  | step running _ _ _ => exact running

theorem Replay.done_running {image : Arm64.Program} {s out : Arm64.State} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (run : Replay image s code obs out) : out.status = .Running := by
  induction run with
  | nil _ live => exact live
  | step _ _ _ _ ih => exact ih

theorem Replay.event_count {image : Arm64.Program} {s out : Arm64.State} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (run : Replay image s code obs out) : obs.length = code.length := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => exact congrArg (· + 1) ih

theorem Replay.append {image : Arm64.Program} {s mid out : Arm64.State}
    {first last : List Arm64.Instr} {left right : List InstructionObservation}
    (front : Replay image s first left mid) (back : Replay image mid last right out) :
    Replay image s (first ++ last) (left ++ right) out := by
  induction front with
  | nil => exact back
  | step live site fetched _ ih => exact .step live site fetched (ih back)

theorem Replay.keeps_code {image : Arm64.Program} {s out : Arm64.State}
    {code : List Arm64.Instr} {events : List InstructionObservation} (replay : Replay image s code events out)
    (admitted : code.all localInstruction = true) (loaded : image.CodeLoaded s.mem) :
    image.CodeLoaded out.mem := by
  induction replay with
  | nil => exact loaded
  | @step s _ i _ _ _ _ _ later ih =>
    simp only [List.all_cons, Bool.and_eq_true] at admitted
    exact ih admitted.2 (local_codeLoaded i admitted.1 s loaded)

private theorem routine_fetch {bytes : List (Array UInt8)} {base : Word} {s : Arm64.State} {off : Nat} {i : Arm64.Instr}
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (fit : off < 2 ^ 64) (decoded : decodeAt (routineImage bytes) off = some i) :
    ((routineImage bytes) base).fetch s.pc = some i := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  change (((routineImage bytes) base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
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

theorem fragment_replay {bytes : List (Array UInt8)} {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine (routineImage bytes) off code = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : ((routineImage bytes) base).CodeLoaded s.mem) (done : (runDecoded code s).status = .Running) :
    ∃ events, Replay ((routineImage bytes) base) s code events (runDecoded code s) := by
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

theorem init_replay {base : Word} (s : Arm64.State) (memory : InitMemory s)
    (code : (initImage base).CodeLoaded s.mem) (pc : s.pc = base) (running : s.status = .Running) :
    ∃ events, Replay (initImage base) s initProgram events ((initialized s).setPC (s.readReg64 .lr)) := by
  rw [← init_execute s memory]
  refine fragment_replay init_image_checked (by simpa using pc) code ?_
  rw [init_execute s memory]
  simpa [initialized, clampedKey, loadedKey] using running

end Crypto.Poly1305.ARM64
