import Proofs.Poly1305.X86BlocksPath

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)

def observations : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s => (s.rip, i, (localAccesses s i).getD []) :: observations rest (step i s)

theorem observations_append (a b : List Instr) (s : Cpu) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, observations, ih, execute, List.foldl_cons]

theorem Replay.observations_eq {bytes : List (Array UInt8)} {base : Word} {a : Authority} {s out : Cpu}
    {ops : List Instr} {events : List Event} (run : Replay bytes base a s ops events out) :
    events = observations ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ seen _ _ ih =>
    simp only [observations, seen, Option.getD_some, ih]

private theorem fragment_data_defined {bytes : List (Array UInt8)} {off : Nat} {ops : List Instr}
    (checked : checkFragment bytes off ops = true) (s : Cpu) : ∃ data, dataEvents ops s = some data := by
  induction ops generalizing off s with
  | nil => exact ⟨[], rfl⟩
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    have form := operation_checked checked.1.1.2
    obtain ⟨a, here⟩ := local_data_defined i s form
    obtain ⟨b, there⟩ := ih checked.2 (step i s)
    exact ⟨a ++ b, by simp [dataEvents, here, there]⟩

set_option maxHeartbeats 6200000 in
theorem fragment_public {bytes : List (Array UInt8)} {off : Nat} {ops : List Instr} {s t : Cpu}
    (checked : checkFragment bytes off ops = true) (pc : s.rip = t.rip)
    (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none)
    (data : dataEvents ops s = dataEvents ops t) :
    observations ops s = observations ops t := by
  induction ops generalizing off s t with
  | nil => rfl
  | cons i rest ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨_, shape⟩, linear⟩, more⟩ := checked
    have form := operation_checked shape
    obtain ⟨hereS, seenS⟩ := local_data_defined i s form
    obtain ⟨hereT, seenT⟩ := local_data_defined i t form
    have size : hereS.length = hereT.length := by
      simpa [seenS, seenT] using local_data_arity i s t form
    obtain ⟨laterS, tailS⟩ := fragment_data_defined more (step i s)
    obtain ⟨laterT, tailT⟩ := fragment_data_defined more (step i t)
    have flat : hereS ++ laterS = hereT ++ laterT := by
      simpa only [dataEvents, seenS, seenT, tailS, tailT, Option.bind_some, Option.map_some, Option.some.injEq] using data
    obtain ⟨observed, later⟩ := List.append_inj flat size
    have event : (s.rip, i, (localAccesses s i).getD []) = (t.rip, i, (localAccesses t i).getD []) := by
      simp [pc, seenS, seenT, observed]
    cases rest with
    | nil => exact congrArg (· :: []) event
    | cons j tail =>
      have beforeS := execute_live_before (i :: j :: tail) s liveS
      have beforeT := execute_live_before (i :: j :: tail) t liveT
      have afterS := execute_live_before (j :: tail) (step i s) liveS
      have afterT := execute_live_before (j :: tail) (step i t) liveT
      have seq : Crypto.X86_64.linear i = true := by simpa using linear
      have stepPC : (step i s).rip = (step i t).rip := by
        rw [form.next_pc beforeS afterS seq, form.next_pc beforeT afterT seq, pc]
      exact congrArg₂ List.cons event (ih more stepPC liveS liveT (by rw [tailS, tailT, later]))

end Crypto.Poly1305.X86_64
