import Proofs.Keccak256.ARM64Execution
import Proofs.ARM64.ImportedStrictReadTrace

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported

/-- Instructions and addresses of a concrete path, with the return entered
exactly once as the last instruction in the caller's instruction list. -/
inductive AddressPath (base : Address) : Arm64.State → List Arm64.Instr → Prop where
  | nil (cpu : Arm64.State) : AddressPath base cpu []
  | step {cpu : Arm64.State} {offset : Nat} {instruction : Arm64.Instr} {code : List Arm64.Instr}
      (pc : cpu.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2^64)
      (decoded : decodeAt offset = some instruction) (permitted : permittedInstruction instruction = true)
      (next : AddressPath base (Arm64.execInstWithSvc Arm64.noSyscalls instruction cpu) code) :
      AddressPath base cpu (instruction :: code)

theorem AddressPath.append {base : Address} {cpu : Arm64.State} {a b : List Arm64.Instr}
    (first : AddressPath base cpu a) (next : AddressPath base (runRoundCode a cpu) b) :
    AddressPath base cpu (a ++ b) := by
  induction first with
  | nil => exact next
  | step atPC fits atCode allowed _ ih => exact .step atPC fits atCode allowed (ih next)

theorem AddressPath.permitted {base : Address} {cpu : Arm64.State} {code : List Arm64.Instr}
    (path : AddressPath base cpu code) : code.all permittedInstruction = true := by
  induction path with
  | nil => rfl
  | step _ _ _ head _ ih => simp only [List.all_cons, head, ih, Bool.and_self]

theorem run_running_before (code : List Arm64.Instr) (cpu : Arm64.State)
    (allowed : code.all permittedInstruction = true)
    (running : (runRoundCode code cpu).status = .Running) : cpu.status = .Running := by
  induction code generalizing cpu with
  | nil => exact running
  | cons inst rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact permitted_running_before inst allowed.1 _ (ih _ allowed.2 running)

theorem AddressPath.execute {base : Address} {cpu : Arm64.State} {code : List Arm64.Instr}
    (path : AddressPath base cpu code) (loaded : (program base).CodeLoaded cpu.mem)
    (allowed : code.all permittedInstruction = true)
    (done : (runRoundCode code cpu).status = .Running) :
    ∃ observations, Execution base cpu code observations (runRoundCode code cpu) := by
  induction path with
  | nil s => exact ⟨[], .nil s done⟩
  | @step s offset inst tail atPC fits decoded _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    have current := run_running_before _ s
      (show (inst :: tail).all permittedInstruction = true by simp [allowed.1, allowed.2]) done
    have nextCode := permitted_codeLoaded inst allowed.1 s loaded
    obtain ⟨observations, steps⟩ := ih nextCode allowed.2 done
    exact ⟨_, .step current (fetch_decoded loaded atPC fits decoded) steps⟩

theorem Execution.run_code {base : Address} {cpu out : Arm64.State} {code : List Arm64.Instr}
    {observations : List InstructionObservation} (execution : Execution base cpu code observations out) :
    runRoundCode code cpu = out := by
  induction execution with
  | nil => rfl
  | step _ _ _ ih => exact ih

theorem Execution.memory_safe {base : Address} {cpu out : Arm64.State} {code : List Arm64.Instr}
    {observations : List InstructionObservation} (execution : Execution base cpu code observations out)
    (allowed : code.all permittedInstruction = true)
    (reads writes : Address → Prop)
    (readBound : ∀ p, (cpu.mem.perm p).r = true → reads p)
    (writeBound : ∀ p, ((cpu.mem.perm p).w && !(cpu.mem.perm p).x) = true → writes p) :
    ObservedDataFootprint reads writes observations := by
  induction execution with
  | nil s _ => simp [ObservedDataFootprint]
  | @step s result i tail seen running _ later ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    let mid := Arm64.execInstWithSvc Arm64.noSyscalls i s
    have next : mid.status = .Running := by
      cases later with
      | nil _ live => exact live
      | step live _ _ => exact live
    have granted := permitted_accesses_allowed i s allowed.1 next
    have stable (p : Address) : mid.mem.perm p = s.mem.perm p :=
      permitted_preserves_permissions i allowed.1 s p
    have remainder := ih allowed.2 (fun p haveRead => readBound p (by rwa [← stable p]))
      (fun p haveWrite => writeBound p (by rwa [← stable p]))
    intro item present access member
    rcases List.mem_cons.mp present with rfl | suffix
    · exact allowed_within_footprint reads writes s.mem.perm s.mem (fun _ => rfl) readBound writeBound
        access (granted access member)
    · exact remainder item suffix access member

/-- A fragment with sequential instructions up to its last slot. The last
instruction may branch, loop, return, or fall through. -/
def Fragment : Nat → List Arm64.Instr → Prop
  | _, [] => True
  | offset, i :: rest => decodeAt offset = some i ∧ offset < 2^64 ∧
    permittedInstruction i = true ∧ (rest ≠ [] → sequentialInstruction i = true) ∧ Fragment (offset + 4) rest

theorem fragment_permitted {offset : Nat} {code : List Arm64.Instr} (verified : Fragment offset code) :
    code.all permittedInstruction = true := by
  induction code generalizing offset with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨verified.2.2.1, ih verified.2.2.2.2⟩

theorem fragment_path {base : Address} {cpu : Arm64.State} {offset : Nat} {code : List Arm64.Instr}
    (verified : Fragment offset code) (pc : cpu.pc = base + BitVec.ofNat 64 offset)
    (done : (runRoundCode code cpu).status = .Running) :
    AddressPath base cpu code := by
  induction code generalizing offset cpu with
  | nil => exact .nil cpu
  | cons i tail ih =>
    obtain ⟨decoded, fits, allowed, linear, checked⟩ := verified
    refine .step pc fits decoded allowed ?_
    cases tail with
    | nil => exact .nil _
    | cons j rest =>
      have live := run_running_before (j :: rest) (Arm64.execInstWithSvc Arm64.noSyscalls i cpu)
        (fragment_permitted checked) done
      have advance := sequential_pc i (linear (by simp)) cpu live
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at advance
      exact ih checked advance done

/-- Turn a reviewed list of decoded sites into a checked fragment. -/
def checkFragment : Nat → List Arm64.Instr → Bool
  | _, [] => true
  | offset, i :: rest => (decide (decodeAt offset = some i ∧ offset < 2^64) &&
    permittedInstruction i && (rest.isEmpty || sequentialInstruction i)) && checkFragment (offset + 4) rest

set_option maxRecDepth 8192 in
theorem checked_fragment {offset : Nat} {code : List Arm64.Instr} (passes : checkFragment offset code = true) :
    Fragment offset code := by
  induction code generalizing offset with
  | nil => trivial
  | cons i rest ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at passes
    obtain ⟨⟨⟨decoded, fits⟩, permitted⟩, linear⟩ := passes.1
    exact ⟨decoded, fits, permitted, fun nonempty => by
      cases rest with
      | nil => contradiction
      | cons _ _ => exact linear, ih passes.2⟩

end Crypto.Keccak256.ARM64
