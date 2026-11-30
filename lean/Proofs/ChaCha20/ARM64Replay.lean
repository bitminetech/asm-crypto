import Proofs.ChaCha20.ARM64Finish
import Proofs.ChaCha20.ARM64Loop
import Proofs.ARM64.ImportedFetchTrace

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

def program (base : Address) : Arm64.Program :=
  Crypto.HMACSHA256.ARM64.programAt
    ⟨0, (blockInstructions ++ xorInstructions).foldl (· ++ ·) #[]⟩ base

def decodeOffset (i : Nat) : Option Arm64.Instr :=
  ((program 0#64).readWordOff i).bind Arm64.decode

theorem fetch_loaded {base : Address} {cpu : Arm64.State} {off : Nat} {i : Arm64.Instr}
    (loaded : (program base).CodeLoaded cpu.mem) (atPC : cpu.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (decoded : decodeOffset off = some i) :
    (program base).fetchMem cpu.mem cpu.pc = some i := by
  apply loaded_fetch_of_fetch loaded
  have relative : (cpu.pc - base).toNat = off := by
    rw [atPC, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have external : ((program base).externAt? cpu.pc).isSome = false := rfl
  simp only [Arm64.Program.fetch, external, Bool.false_eq_true, if_false]
  change ((program base).readWordOff (cpu.pc - base).toNat).bind Arm64.decode = _
  rw [relative]
  exact decoded

inductive Replay (base : Address) :
    Arm64.State → List Arm64.Instr → List InstructionObservation → Arm64.State → Prop where
  | nil (cpu : Arm64.State) (running : cpu.status = .Running) : Replay base cpu [] [] cpu
  | step {cpu out : Arm64.State} {head : Arm64.Instr} {tail : List Arm64.Instr}
      {seen : List InstructionObservation}
      (running : cpu.status = .Running)
      (fetched : (program base).fetchMem cpu.mem cpu.pc = some head)
      (later : Replay base (execute head cpu) tail seen out) :
      Replay base cpu (head :: tail) (instructionObservation head cpu :: seen) out

theorem Replay.append {base : Address} {cpu mid out : Arm64.State} {a b : List Arm64.Instr}
    {x y : List InstructionObservation} (first : Replay base cpu a x mid)
    (rest : Replay base mid b y out) : Replay base cpu (a ++ b) (x ++ y) out := by
  induction first with
  | nil => exact rest
  | step running fetched _ ih => exact .step running fetched (ih rest)

theorem Replay.steps {base : Address} {cpu out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (replay : Replay base cpu code events out)
    (allowed : code.all permittedInstruction = true) :
    Arm64.Steps (program base) cpu out := by
  induction replay with
  | nil => exact .refl _
  | @step cpu out i tail seen running fetched later ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    have place : (program base).evalInst i cpu = execute i cpu := by
      have good := allowed.1
      cases i <;> simp only [permittedInstruction, Bool.false_eq_true] at good <;> rfl
    refine .step (.exec running fetched) ?_
    rw [place]
    exact ih allowed.2

theorem Replay.loaded_after {base : Address} {cpu out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (replay : Replay base cpu code events out)
    (allowed : code.all permittedInstruction = true) (loaded : (program base).CodeLoaded cpu.mem) :
    (program base).CodeLoaded out.mem := by
  induction replay with
  | nil => exact loaded
  | @step cpu out i tail seen _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact ih allowed.2 (permitted_codeLoaded i allowed.1 cpu loaded)

def checkFragment : Nat → List Arm64.Instr → Bool
  | _, [] => true
  | off, i :: tail =>
      decide (decodeOffset off = some i ∧ off < 2 ^ 64) && permittedInstruction i &&
        (tail.isEmpty || sequentialInstruction i) && checkFragment (off + 4) tail

theorem fragment_permitted {off : Nat} {code : List Arm64.Instr}
    (h : checkFragment off code = true) : code.all permittedInstruction = true := by
  induction code generalizing off with
  | nil => rfl
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true] at h
    simp [h.1.1.2, ih h.2]

theorem earlier_running (code : List Arm64.Instr) (cpu : Arm64.State)
    (allowed : code.all permittedInstruction = true) (final : (runDecoded code cpu).status = .Running) :
    cpu.status = .Running := by
  induction code generalizing cpu with
  | nil => exact final
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact permitted_running_before i allowed.1 cpu (ih (execute i cpu) allowed.2 final)

theorem fragment_replay {base : Address} {cpu : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkFragment off code = true) (pc : cpu.pc = base + BitVec.ofNat 64 off)
    (loaded : (program base).CodeLoaded cpu.mem) (done : (runDecoded code cpu).status = .Running) :
    ∃ events, Replay base cpu code events (runDecoded code cpu) ∧
      (program base).CodeLoaded (runDecoded code cpu).mem := by
  induction code generalizing cpu off with
  | nil => exact ⟨[], .nil cpu done, loaded⟩
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, fits⟩, allowed⟩, linear⟩, rest⟩ := checked
    let next := execute i cpu
    have permissible := fragment_permitted rest
    have live := earlier_running tail next permissible done
    have fetched := fetch_loaded loaded pc fits decoded
    have here := permitted_running_before i allowed cpu live
    have there := permitted_codeLoaded i allowed cpu loaded
    cases tail with
    | nil => exact ⟨_, .step here fetched (.nil next live), there⟩
    | cons j tail =>
      have moved := sequential_pc i (by simpa using linear) cpu live
      change next.pc = _ at moved
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      obtain ⟨events, seen, finalLoaded⟩ := ih rest moved there done
      exact ⟨_, .step here fetched seen, finalLoaded⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 36000000 in
theorem fragments_checked :
    checkFragment 0 (saveCode ++ loadCode) = true ∧
    checkFragment roundStart loopRoundCode = true ∧
    checkFragment feedStart (feedCode ++ storesCode ++ returnCode) = true := by
  decide +kernel

theorem run_append (a b : List Arm64.Instr) (cpu : Arm64.State) :
    runDecoded (a ++ b) cpu = runDecoded b (runDecoded a cpu) := by
  induction a generalizing cpu with
  | nil => rfl
  | cons instruction rest ih => exact ih (execute instruction cpu)

def loopPath (n : Nat) : List Arm64.Instr := (List.replicate n loopRoundCode).flatten

attribute [local irreducible] runDecoded

set_option maxHeartbeats 2000000 in
private theorem advance_body (n : Nat) (bounded : n < 10) (cpu : Arm64.State)
    (timer : cpu.readReg64 .x16 = BitVec.ofNat 64 (n + 1)) :
    let out := runDecoded loopRoundCode cpu
    out.pc = cpu.pc + (if n = 0 then 392#64 else 0#64) ∧
      out.readReg64 .x16 = BitVec.ofNat 64 n ∧ out.status = cpu.status := by
  let body := runDecoded (doubleCode.map armInstruction) cpu
  have effect := execute_round_operations doubleCode cpu
  change readWords body = _ ∧ stable body = _ ∧ nonvolatile body = _ ∧
    body.readReg64 .x16 = _ ∧ body.pc = _ at effect
  let i : Fin 10 := ⟨n, bounded⟩
  have endControl := control_effect body i (effect.2.2.2.1.trans timer)
  rw [loopRoundCode, run_append]
  change (runDecoded controlCode body).pc = _ ∧ _
  refine ⟨?_, endControl.2.1, ?_⟩
  · rw [endControl.1, effect.2.2.2.2]
    have len : BitVec.ofNat 64 (4 * doubleCode.length) = 384#64 := by decide +kernel
    by_cases last : n = 0 <;> simp [i, last, len, BitVec.add_assoc]
  · have first : (controlStable (runDecoded controlCode body)).status = (controlStable body).status :=
      congrArg Arm64.State.status endControl.2.2.2.1
    have next : (stable body).status = (stable cpu).status :=
      congrArg Arm64.State.status effect.2.1
    exact (show (runDecoded controlCode body).status = body.status from first).trans
      (show body.status = cpu.status from next)

theorem loop_replay (n : Nat) (bounded : n ≤ 10) {base : Address} (cpu : Arm64.State)
    (origin : cpu.pc = base + BitVec.ofNat 64 roundStart) (live : cpu.status = .Running)
    (timer : cpu.readReg64 .x16 = BitVec.ofNat 64 n) (loaded : (program base).CodeLoaded cpu.mem) :
    ∃ events, Replay base cpu (loopPath n) events (runLoop n cpu) ∧
      (program base).CodeLoaded (runLoop n cpu).mem := by
  induction n generalizing cpu with
  | zero => exact ⟨[], .nil cpu live, loaded⟩
  | succ n ih =>
    let next := runDecoded loopRoundCode cpu
    have effect := advance_body n (by omega) cpu timer
    change next.pc = _ ∧ next.readReg64 .x16 = _ ∧ next.status = _ at effect
    have nextLive := effect.2.2.trans live
    obtain ⟨start, head, keeps⟩ := fragment_replay fragments_checked.2.1 origin loaded nextLive
    cases n with
    | zero =>
      simpa [loopPath, runLoop] using
        (show ∃ e, Replay base cpu loopRoundCode e next ∧ (program base).CodeLoaded next.mem from
          ⟨start, head, keeps⟩)
    | succ n =>
      have again : next.pc = base + BitVec.ofNat 64 roundStart := by simpa [origin] using effect.1
      obtain ⟨tailEvents, tail, rest⟩ := ih (by omega) next again nextLive effect.2.1 keeps
      refine ⟨start ++ tailEvents, ?_, rest⟩
      simpa only [loopPath, List.replicate_succ, List.flatten_cons, runLoop] using head.append tail

end Crypto.ChaCha20.ARM64
