import Proofs.KzgBitReversal.X86Sites

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.ChaCha20.X86_64 (execute)

def observations : List Instr → Cpu → List Event
  | [], _ => []
  | i :: tail, s => (s.rip, i, (localAccesses s i).getD []) :: observations tail (step i s)

def observedData : List Instr → Cpu → List (List DataAccess)
  | [], _ => []
  | i :: tail, s => (localAccesses s i).getD [] :: observedData tail (step i s)

theorem observations_append (a b : List Instr) (s : Cpu) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observations, ih, execute, List.foldl_cons]

theorem observedData_append (a b : List Instr) (s : Cpu) :
    observedData (a ++ b) s = observedData a s ++ observedData b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observedData, ih, execute, List.foldl_cons]

theorem Replay.observations_eq {bytes : List (Array UInt8)} {base : Val} {rights : Authority}
    {s t : Cpu} {code : List Instr} {events : List Event} (run : Replay bytes base rights s code events t) :
    events = observations code s := by
  induction run with
  | nil => rfl
  | step _ _ _ h _ _ ih => simp only [observations, h, Option.getD_some, ih]

theorem entry_guard_data (s : Cpu) :
    observedData (entryGuard) s = List.replicate (entryGuard).length [] := rfl

theorem setup_data (s : Cpu) :
    observedData (setup) s = List.replicate (setup).length [] := rfl

theorem reverse_setup_data (s : Cpu) :
    observedData (setupReverse) s = List.replicate (setupReverse).length [] := rfl

theorem reverse_guard_data (s : Cpu) :
    observedData (reverseGuard) s = List.replicate (reverseGuard).length [] := rfl

theorem reverse_data_data (s : Cpu) :
    observedData (reverseData ++ [reverseBack]) s = List.replicate (reverseData ++ [reverseBack]).length [] := rfl

theorem paired_data (s : Cpu) :
    observedData (paired) s = List.replicate (paired).length [] := rfl

theorem addresses_data (s : Cpu) :
    observedData (addresses) s = List.replicate (addresses).length [] := rfl

theorem advance_data (s : Cpu) :
    observedData (advance) s = List.replicate (advance).length [] := rfl

theorem cursor_data (s : Cpu) :
    observedData (cursorCode) s = List.replicate (cursorCode).length [] := rfl

theorem exchange_branch_data (s : Cpu) :
    observedData ([exchangeBranch]) s = List.replicate ([exchangeBranch]).length [] := rfl

theorem fragment_public {off : Nat} {code : List Instr} {s t : Cpu}
    (verified : checkFragment off code = true) (pc : s.rip = t.rip)
    (sLive : (execute code s).ms = none) (tLive : (execute code t).ms = none)
    (data : observedData code s = observedData code t) : observations code s = observations code t := by
  induction code generalizing off s t with
  | nil => rfl
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨⟨⟨_, supported⟩, linear⟩, further⟩ := verified
    have known : LocalForm i := by
      simp only [checkedForm, Bool.or_eq_true, decide_eq_true_eq] at supported
      exact supported.elim (fun h => .ordinary (Crypto.Poly1305.X86_64.operation_checked h)) .scanBit
    obtain ⟨dataNow, dataLater⟩ := List.cons.inj data
    have here : (s.rip, i, (localAccesses s i).getD []) = (t.rip, i, (localAccesses t i).getD []) := by
      rw [pc, dataNow]
    cases tail with
    | nil => exact congrArg (· :: []) here
    | cons j rest =>
      have firstS := earlier_live (i :: j :: rest) s sLive
      have firstT := earlier_live (i :: j :: rest) t tLive
      have secondS := earlier_live (j :: rest) (step i s) sLive
      have secondT := earlier_live (j :: rest) (step i t) tLive
      have straight : Crypto.X86_64.linear i = true := by simpa using linear
      have nextPC : (step i s).rip = (step i t).rip := by
        rw [linear_pc i s known firstS secondS straight, linear_pc i t known firstT secondT straight, pc]
      exact congrArg₂ List.cons here (ih further nextPC sLive tLive dataLater)

end Crypto.KzgBitReversal.X86_64
