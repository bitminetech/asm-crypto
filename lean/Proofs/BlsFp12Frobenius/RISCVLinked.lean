import Proofs.BlsFp12Frobenius.RISCVGeometry
import Proofs.BlsFp2MulStandard.RISCVSchedule

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.RISCV64 (Addr CPU Access Memory memoryEvent)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow allPerm_eq_of_perm within_scope)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.Keccak256 (byteLength)

abbrev NegateReplay (base : Addr) (s : CPU) (events : List (List Access)) (out : CPU) :=
  Crypto.P256.ModAdd.RISCV64.Linked.Replay BlsFpNeg.StandardImage.riscvInstructions (negateSite base) s events out

def nativeEvents (events : List (List Access)) : List (List Observation) :=
  events.map (List.map Observation.native)

inductive Path (base : Addr) : CPU → List (List Observation) → CPU → Prop where
  | nil (s : CPU) : Path base s [] s
  | localStep {s mid out : CPU} {one rest : List (List Observation)}
      (front : Replay riscvInstructions base s one mid) (tail : Path base mid rest out) :
      Path base s (one ++ rest) out
  | negate {s mid out : CPU} {one : List (List Access)} {rest : List (List Observation)}
      (front : NegateReplay base s one mid) (tail : Path base mid rest out) :
      Path base s (nativeEvents one ++ rest) out
  | multiply {s mid out : CPU} {one : List (List Access)} {rest : List (List Observation)}
      (target : s.pc = multiplySite base) (front : BlsFp2MulStandard.RISCV64.Path s s one mid)
      (tail : Path base mid rest out) : Path base s (nativeEvents one ++ rest) out

theorem Path.append {base : Addr} {s mid out : CPU} {first last : List (List Observation)}
    (front : Path base s first mid) (later : Path base mid last out) : Path base s (first ++ last) out := by
  induction front with
  | nil => exact later
  | localStep front _ ih => simpa only [List.append_assoc] using Path.localStep front (ih later)
  | negate front _ ih => simpa only [List.append_assoc] using Path.negate front (ih later)
  | multiply target front _ ih => simpa only [List.append_assoc] using Path.multiply target front (ih later)

theorem Observation.borrowed {scope : BorrowScope} {mem : Memory} (grant : ScopedPermissions scope mem)
    (event : Observation) (permitted : event.permitted mem = true) : CallAccess scope event.event := by
  cases event with
  | native access => exact permitted_access_borrow grant access permitted
  | halfwordRead a =>
    refine ⟨?_, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩
    intro p h
    obtain ⟨i, hi, rfl⟩ := h
    have readable : mem.canRead a 2 = true := (Bool.and_eq_true_iff.mp permitted).2
    have all : mem.allPerm (·.r) a 2 = true := (Bool.and_eq_true_iff.mp readable).1
    exact grant.read _ ((allPerm_true_iff _ _ _ _).mp all i hi)

theorem Observation.within {scope : BorrowScope} {event : Observation}
    (right : CallAccess scope event.event) : event.Within scope.protected := by
  cases event with
  | native _ => exact within_scope right
  | halfwordRead a => exact fun i h => right.1 _ ⟨i, h, rfl⟩

theorem Replay.rights {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events : List (List Observation)}
    (exec : Replay bytes base s events t) {scope : BorrowScope} (grant : ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope a.event := by
  induction exec with
  | nil => simp
  | @step s t op events _ allowed _ ih =>
    intro e seen event inside
    rcases List.mem_cons.mp seen with rfl | later
    · exact Observation.borrowed grant event (List.all_eq_true.mp allowed _ inside)
    · exact ih (grant.preserved (op.permissions s)) e later event inside

theorem Replay.frame {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events : List (List Observation)}
    (run : Replay bytes base s events t) {scope : BorrowScope} (grant : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem ∧ ∀ p, ¬ scope.exclusive p → t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => exact ⟨grant, fun _ _ => rfl⟩
  | @step s t op events _ allowed _ ih =>
    obtain ⟨late, unchanged⟩ := ih (grant.preserved (op.permissions s))
    refine ⟨late, fun p out => (unchanged p out).trans (op.protected_cell s p allowed ?_)⟩
    exact Bool.eq_false_iff.mpr (fun h => out (grant.write p h))

theorem replay_frames {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {events : List (List Access)} {scope : BorrowScope} (segment : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t)
    (authority : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem ∧ ∀ p, ¬ scope.exclusive p → t.mem.cells p = s.mem.cells p := by
  induction segment with
  | nil => exact ⟨authority, fun _ _ => rfl⟩
  | @step s _ op _ _ allowed _ ih =>
    obtain ⟨kept, frame⟩ := ih (authority.preserved (op.permissions s))
    refine ⟨kept, fun p outside => (frame p outside).trans ?_⟩
    apply op.protected_cell s p allowed
    cases h : ((s.mem.perm p).w && !(s.mem.perm p).x)
    · rfl
    · exact False.elim (outside (authority.write p h))

theorem Path.frame {base : Addr} {s t : CPU} {events : List (List Observation)}
    (run : Path base s events t) {scope : BorrowScope} (grant : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem ∧ ∀ p, ¬ scope.exclusive p → t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => exact ⟨grant, fun _ _ => rfl⟩
  | localStep front _ ih =>
    obtain ⟨middle, first⟩ := front.frame grant
    obtain ⟨final, last⟩ := ih middle
    exact ⟨final, fun p out => (last p out).trans (first p out)⟩
  | negate front _ ih =>
    obtain ⟨middle, first⟩ := replay_frames front grant
    obtain ⟨final, last⟩ := ih middle
    exact ⟨final, fun p out => (last p out).trans (first p out)⟩
  | multiply _ front _ ih =>
    obtain ⟨middle, first⟩ := front.outer_frame grant
    obtain ⟨final, last⟩ := ih middle
    exact ⟨final, fun p out => (last p out).trans (first p out)⟩

theorem nativeRights {scope : BorrowScope} {events : List (List Access)}
    (proof : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) :
    ∀ e ∈ nativeEvents events, ∀ a ∈ e, CallAccess scope a.event := by
  intro e he a ha
  obtain ⟨native, found, rfl⟩ := List.mem_map.mp he
  obtain ⟨access, recorded, rfl⟩ := List.mem_map.mp ha
  exact proof native found access recorded

theorem Path.rights {base : Addr} {s t : CPU} {events : List (List Observation)}
    (run : Path base s events t) {scope : BorrowScope} (grant : ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope a.event := by
  induction run with
  | nil => simp
  | localStep front _ ih =>
    intro e he
    rcases List.mem_append.mp he with hit | hit
    · exact front.rights grant e hit
    · exact ih (front.frame grant).1 e hit
  | negate front _ ih =>
    intro e he
    rcases List.mem_append.mp he with hit | hit
    · exact nativeRights (front.borrowed_accesses grant) e hit
    · exact ih (replay_frames front grant).1 e hit
  | multiply _ front _ ih =>
    intro e he
    rcases List.mem_append.mp he with hit | hit
    · exact nativeRights (front.borrowed_accesses grant) e hit
    · exact ih (front.outer_frame grant).1 e hit

end Crypto.BlsFp12Frobenius.RISCV64
