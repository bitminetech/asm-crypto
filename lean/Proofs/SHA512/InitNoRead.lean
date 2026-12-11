import Proofs.Poly1305.ARM64Scheduling
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.SHA512

open Crypto.ARM64.Imported Crypto.Baseline
open Classical

/-- Suppress read grants within the state for an auxiliary replay. Byte values and write
and execute grants remain those of the caller's memory. -/
noncomputable def maskStateReads (state : Region) (m : Arm64.Memory) : Arm64.Memory :=
  ⟨fun p => if state.Contains p then
      (m.cells p).map fun (perm, byte) => (perm.map fun flags => {flags with r := false}, byte)
    else m.cells p⟩

theorem mask_outside {state : Region} {m : Arm64.Memory} {p : Address}
    (outside : ¬state.Contains p) : (maskStateReads state m).cells p = m.cells p := by
  simp [maskStateReads, outside]

theorem mask_read8 (state : Region) (m : Arm64.Memory) (p : Address) :
    (maskStateReads state m).read8 p = m.read8 p := by
  by_cases inside : state.Contains p
  · cases record : m.cells p with
    | none => simp [Arm64.Memory.read8, maskStateReads, inside, record]
    | some pair =>
      obtain ⟨perm, byte⟩ := pair
      simp [Arm64.Memory.read8, maskStateReads, inside, record]
  · unfold Arm64.Memory.read8
    rw [mask_outside inside]

theorem mask_flags (state : Region) (m : Arm64.Memory) (p : Address) :
    ((maskStateReads state m).perm p).w = (m.perm p).w ∧
    ((maskStateReads state m).perm p).x = (m.perm p).x := by
  by_cases inside : state.Contains p
  · cases record : m.cells p with
    | none => simp [Arm64.Memory.perm, maskStateReads, inside, record]
    | some pair =>
      obtain ⟨perm, byte⟩ := pair
      cases perm <;> simp [Arm64.Memory.perm, maskStateReads, inside, record, Arm64.Perm.rwx]
  · rw [show (maskStateReads state m).perm p = m.perm p from
      congrArg (fun cell => match cell with | some (some q, _) => some q.rwx | _ => none)
        (mask_outside inside)]
    exact ⟨rfl, rfl⟩

theorem mask_noRead (state : Region) (m : Arm64.Memory) (p : Address) (inside : state.Contains p) :
    ((maskStateReads state m).perm p).r = false := by
  cases record : m.cells p with
  | none => simp [Arm64.Memory.perm, maskStateReads, inside, record]
  | some pair =>
    obtain ⟨perm, byte⟩ := pair
    cases perm <;> simp [Arm64.Memory.perm, maskStateReads, inside, record, Arm64.Perm.rwx]

theorem mask_canWrite (state : Region) (m : Arm64.Memory) (p : Address) (n : Nat) :
    (maskStateReads state m).canWrite p n = m.canWrite p n := by
  unfold Arm64.Memory.canWrite
  apply Bool.eq_iff_iff.mpr
  simp only [allPerm_true_iff]
  constructor <;> intro h j hj
  · simpa only [(mask_flags state m _).1, (mask_flags state m _).2] using h j hj
  · simpa only [(mask_flags state m _).1, (mask_flags state m _).2] using h j hj

theorem mask_canExec (state : Region) (m : Arm64.Memory) (p : Address) (n : Nat) :
    (maskStateReads state m).canExec p n = m.canExec p n := by
  unfold Arm64.Memory.canExec
  apply Bool.eq_iff_iff.mpr
  simp only [allPerm_true_iff]
  constructor <;> intro h j hj
  · simpa only [(mask_flags state m _).2] using h j hj
  · simpa only [(mask_flags state m _).2] using h j hj

theorem mask_byteRead {state : Region} {m : Arm64.Memory} {p : Address} (outside : ¬state.Contains p) :
    (maskStateReads state m).canRead p 1 = m.canRead p 1 := by
  unfold Arm64.Memory.canRead Arm64.Memory.allPerm Arm64.Memory.allNoLazyFree Arm64.Memory.perm Arm64.Memory.isLazyFree
  rw [mask_outside outside]
  rfl

theorem mask_code {image : Arm64.Program} {m : Arm64.Memory} {state : Region}
    (code : image.CodeLoaded m)
    (outside : ∀ i < image.code.length, ¬state.Contains (image.base + BitVec.ofNat 64 i)) :
    image.CodeLoaded (maskStateReads state m) := by
  obtain ⟨aligned, extent, loaded⟩ := codeLoaded_iff.mp code
  apply codeLoaded_iff.mpr
  refine ⟨aligned, extent, fun i hi => ?_⟩
  let p := image.base + BitVec.ofNat 64 i
  obtain ⟨byte, perm, lazy⟩ := loaded i hi
  refine ⟨(mask_read8 _ _ _).trans byte, ?_, ?_⟩
  · change (maskStateReads state m).perm p = _
    unfold Arm64.Memory.perm
    rw [mask_outside (outside i hi)]
    exact perm
  · change (maskStateReads state m).isLazyFree p = false
    unfold Arm64.Memory.isLazyFree
    rw [mask_outside (outside i hi)]
    exact lazy

theorem arm_noDataRead {image : Arm64.Program} {s out : Arm64.State} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (run : Crypto.Poly1305.ARM64.Replay image s code obs out)
    (allowed : code.all Crypto.Poly1305.ARM64.localInstruction = true) {state : Region}
    (unreadable : ∀ p, state.Contains p → (s.mem.perm p).r = false) :
    ∀ e ∈ obs, ∀ a ∈ e.accesses, a.write = false →
      ∀ j < a.bytes, ¬state.Contains (a.address + BitVec.ofNat 64 j) := by
  induction run with
  | nil => simp
  | @step before _ i tail _ _ _ _ rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    intro e h
    rcases List.mem_cons.mp h with rfl | later
    · intro a present reading j within inState
      have ok := Crypto.Poly1305.ARM64.local_accesses i before allowed.1 rest.running a present
      simp only [DataAccess.Allowed, reading, Bool.false_eq_true, if_false, Arm64.Memory.canRead,
        Bool.and_eq_true] at ok
      have granted := (allPerm_true_iff _ _ _ _).mp ok.1 j within
      rw [unreadable _ inState] at granted
      contradiction
    · exact ih allowed.2 (fun p h => by
        change ((Arm64.execInstWithSvc Arm64.noSyscalls i before).mem.perm p).r = false
        rw [Crypto.Poly1305.ARM64.local_permissions i allowed.1 before p]
        exact unreadable p h) e later

open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.Poly1305.RISCV64 (Op Replay)

theorem rv_noDataRead {bytes : List (Array UInt8)} {base : Address} {s out : CPU} {code : List Op}
    {events : List (List Access)} (run : Replay bytes base s code events out) {state : Region}
    (unreadable : ∀ p, state.Contains p → (s.mem.perm p).r = false) :
    ∀ e ∈ events, ∀ address width, Access.read address width ∈ e →
      ∀ j < width.bytes, ¬state.Contains (address + BitVec.ofNat 64 j) := by
  induction run with
  | nil => simp
  | @step before _ op tail _ _ grants _ ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl | later
    · intro address width member j within inState
      have ok := List.all_eq_true.mp grants (.read address width) member
      simp only [Access.permitted, Arm64.Memory.canRead, Bool.and_eq_true] at ok
      have granted := (allPerm_true_iff _ _ _ _).mp ok.2.1 j within
      rw [unreadable _ inState] at granted
      contradiction
    · exact ih (fun p h => by rw [op.permissions before p]; exact unreadable p h) e later

end Crypto.SHA512
