import Proofs.Poly1305.ARM64InitTrace

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)

private def usesKey : Arm64.Instr → Bool
  | .ldp .. => true
  | _ => false

private def keyLive : List Arm64.Instr → Bool
  | [] => true
  | i :: tail =>
      (i != .moveWide .W64 .MOVZ .x0 0 0 || !(tail.any usesKey)) && keyLive tail

private theorem access_form (s : Arm64.State) {i : Arm64.Instr} (member : i ∈ initProgram)
    {a : DataAccess} (observed : a ∈ dataAccesses i s) :
    (usesKey i = true ∧ ∃ off : Nat, off + 8 ≤ 32 ∧ a = ⟨false, s.readReg64 .x0 + BitVec.ofNat 64 off, 8⟩) ∨
    (∃ off : Nat, off + 8 ≤ 64 ∧ a = ⟨true, s.readReg64 .x1 + BitVec.ofNat 64 off, 8⟩) := by
  simp only [initProgram, initLoad, initClamp, initStores, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp (config := {decide := true}) [dataAccesses, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, BitVec.add_assoc, BitVec.reduceAdd] at observed
  all_goals first | subst a | rcases observed with rfl | rfl
  all_goals first
    | (refine .inl ⟨rfl, 0, by decide, ?_⟩; simp; done)
    | exact .inl ⟨rfl, 8, by decide, rfl⟩
    | exact .inl ⟨rfl, 16, by decide, rfl⟩
    | exact .inl ⟨rfl, 24, by decide, rfl⟩
    | (refine .inr ⟨0, by decide, ?_⟩; simp; done)
    | exact .inr ⟨8, by decide, rfl⟩
    | exact .inr ⟨16, by decide, rfl⟩
    | exact .inr ⟨24, by decide, rfl⟩
    | exact .inr ⟨32, by decide, rfl⟩
    | exact .inr ⟨40, by decide, rfl⟩
    | exact .inr ⟨48, by decide, rfl⟩
    | exact .inr ⟨56, by decide, rfl⟩

private theorem init_path_accesses {base : Word} {entry before out : Arm64.State}
    {code : List Arm64.Instr} {obs : List InstructionObservation}
    (run : Replay (initImage base) before code obs out) {scope : BorrowScope} {off : Nat}
    (fit : off + 4 * code.length ≤ 80)
    (pc : before.pc = base + BitVec.ofNat 64 off)
    (checked : checkStraightLine initImage off code = true)
    (ready : keyLive code = true)
    (members : ∀ i ∈ code, i ∈ initProgram)
    (keyReg : code.any usesKey = true → before.readReg64 .x0 = entry.readReg64 .x0)
    (stateReg : before.readReg64 .x1 = entry.readReg64 .x1)
    (codeScope : ∀ j < 80, scope.protected (base + BitVec.ofNat 64 j))
    (keyScope : ∀ j < 32, scope.protected (entry.readReg64 .x0 + BitVec.ofNat 64 j))
    (stateScope : ∀ j < 64, scope.exclusive (entry.readReg64 .x1 + BitVec.ofNat 64 j)) :
    ∀ e ∈ obs, CallAccess scope (observedAccessEvent e) := by
  induction run generalizing off with
  | nil => simp
  | @step s out i tail obs _ _ _ rest ih =>
    have present := members i List.mem_cons_self
    have keyPtr (reads : usesKey i = true) := keyReg (List.any_eq_true.mpr ⟨i, List.mem_cons_self, reads⟩)
    intro e member
    rcases List.mem_cons.mp member with rfl | later
    · refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
      · rintro p (⟨j, hj, rfl⟩ | ⟨a, uses, read, j, hj, rfl⟩)
        · change scope.protected (s.pc + BitVec.ofNat 64 j)
          rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
          simp only [List.length_cons] at fit
          exact codeScope _ (by omega)
        · change a ∈ dataAccesses i s at uses
          rcases access_form s present uses with ⟨reads, offset, bound, rfl⟩ | ⟨offset, bound, rfl⟩
          · change j < 8 at hj
            change scope.protected (s.readReg64 .x0 + BitVec.ofNat 64 offset + BitVec.ofNat 64 j)
            rw [keyPtr reads, BitVec.add_assoc, ← BitVec.ofNat_add]
            exact keyScope _ (by omega)
          · contradiction
      · rintro p ⟨a, uses, writes, j, hj, rfl⟩
        change a ∈ dataAccesses i s at uses
        rcases access_form s present uses with ⟨_, offset, bound, rfl⟩ | ⟨offset, bound, rfl⟩
        · contradiction
        · change j < 8 at hj
          change scope.exclusive (s.readReg64 .x1 + BitVec.ofNat 64 offset + BitVec.ofNat 64 j)
          rw [stateReg, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact stateScope _ (by omega)
    · cases tail with
      | nil =>
        cases rest
        simp at later
      | cons k tail =>
        simp only [checkStraightLine, Bool.and_eq_true] at checked
        have seq := checked.1.2
        have live := rest.running
        have next := linear_pc i (by simpa using seq) s live
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at next
        have onBody : i ∈ initLoad ++ initClamp ++ initStores := by
          rcases List.mem_append.mp present with inPrefix | ret
          · exact inPrefix
          · have same := List.mem_singleton.mp ret
            subst i
            have : sequential (.ret .lr) = true := by simpa using seq
            cases this
        obtain ⟨_, key, state, _⟩ := init_arguments_after i onBody s live
        simp only [keyLive, Bool.and_eq_true] at ready
        apply ih (off := off + 4) _ next (by simpa only [checkStraightLine, Bool.and_eq_true] using checked.2) (by simpa only [keyLive, Bool.and_eq_true] using ready.2)
          (fun j h => members j (List.mem_cons_of_mem _ h)) _ (state.trans stateReg) e later
        · simp only [List.length_cons] at fit ⊢
          omega
        · intro readLater
          have noStatus : i ≠ .moveWide .W64 .MOVZ .x0 0 0 := by
            intro isStatus
            simp [isStatus, readLater] at ready
          rw [key, if_neg noStatus]
          exact keyReg (by simp [readLater])

theorem init_footprint {base : Word} {s out : Arm64.State} {obs : List InstructionObservation}
    (run : Replay (initImage base) s initProgram obs out) (pc : s.pc = base) {scope : BorrowScope}
    (codeScope : ∀ j < 80, scope.protected (base + BitVec.ofNat 64 j))
    (keyScope : ∀ j < 32, scope.protected (s.readReg64 .x0 + BitVec.ofNat 64 j))
    (stateScope : ∀ j < 64, scope.exclusive (s.readReg64 .x1 + BitVec.ofNat 64 j)) :
    ∀ e ∈ obs, CallAccess scope (observedAccessEvent e) :=
  init_path_accesses (entry := s) run (off := 0) (by decide +kernel) (by simpa using pc)
    init_image_checked (by decide +kernel) (fun _ h => h) (fun _ => rfl) rfl codeScope keyScope stateScope

end Crypto.Poly1305.ARM64
