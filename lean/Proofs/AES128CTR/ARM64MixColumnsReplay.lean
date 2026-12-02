import Proofs.AES128CTR.ARM64MixLoop
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine run_append)

set_option maxRecDepth 8192 in
theorem mix_columns_replay_bound :
    checkStraightLine (routineImage mixInstructions) 0x98 [skipFinalColumns] = true ∧
    checkStraightLine (routineImage mixInstructions) 0x9c (finishColumnsCode ++ storeColumnsCode) = true := by
  decide +kernel

attribute [local irreducible] runDecoded finishColumnsCode storeColumnsCode

def mixPublicRegisters : List (BitVec 5) := [0#5, 1#5, 2#5, 30#5]

def mixColumnEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents [skipFinalColumns] s ++ (if mixColumnMode s then
    decodedEvents (finishColumnsCode ++ storeColumnsCode) (runDecoded [skipFinalColumns] s) else [])

theorem mix_column_event_bound (s : Arm64.State) : (mixColumnEvents s).length ≤ 36 := by
  unfold mixColumnEvents
  split <;> simp only [List.length_append, decodedEvents_length] <;> decide +kernel

private theorem columns_run_path (s selected : Arm64.State)
    (branch : runDecoded [skipFinalColumns] s = selected) :
    completeMixColumns s = if mixColumnMode s then runDecoded (finishColumnsCode ++ storeColumnsCode) selected
      else selected := by
  unfold completeMixColumns
  rw [branch, run_append]

theorem complete_mix_columns_observed (base : BitVec 64) (s : Arm64.State)
    (pc : s.pc = CtrRoutine.mix.address base + 0x98#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem)
    (reads : mixColumnMode s = true → ColumnReads s)
    (writes : ∀ i : Fin 8, s.mem.canWrite (planeAddress (mixBuffer s) i) 8 = true) :
    CtrNativeRun base s (mixColumnEvents s) (completeMixColumns s) := by
  let selected := runDecoded [skipFinalColumns] s
  have branch := skip_final_columns_effect s
  have running : selected.status = .Running := by
    change (runDecoded [skipFinalColumns] s).status = _
    rw [branch]
    exact live
  have front := native_observed_fragment (routine := .mix) mix_columns_replay_bound.1 pc loaded running
  have path := columns_run_path s selected rfl
  have done : (completeMixColumns s).status = .Running :=
    (complete_mix_columns_effect s reads writes).2.2.2.2.2.2.1.trans live
  by_cases columns : mixColumnMode s = true
  · have atBody : selected.pc = CtrRoutine.mix.address base + 0x9c#64 := by
      change (runDecoded [skipFinalColumns] s).pc = _
      rw [branch, if_pos columns]
      change s.pc + 4#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    rw [path, if_pos columns] at done ⊢
    have body := native_observed_fragment (routine := .mix) mix_columns_replay_bound.2 atBody
      (front.keeps_code loaded) done
    simpa only [mixColumnEvents, if_pos columns] using front.append body
  · rw [path, if_neg columns]
    simpa only [mixColumnEvents, if_neg columns, List.append_nil] using front

set_option maxRecDepth 8192 in
theorem mix_columns_public_trace {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters mixPublicRegisters s t) (pc : s.pc = CtrRoutine.mix.address base + 0x98#64)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem)
    (finishS : (completeMixColumns s).status = .Running) (finishT : (completeMixColumns t).status = .Running) :
    mixColumnEvents s = mixColumnEvents t ∧ PublicRegisters mixPublicRegisters (completeMixColumns s) (completeMixColumns t) := by
  let selectS := runDecoded [skipFinalColumns] s
  let selectT := runDecoded [skipFinalColumns] t
  have active (u : Arm64.State) (live : u.status = .Running) : (runDecoded [skipFinalColumns] u).status = .Running := by
    rw [skip_final_columns_effect]; exact live
  obtain ⟨guard, next⟩ := observed_fragment_public (routine := .mix) mix_columns_replay_bound.1
    (by decide +kernel) (by decide +kernel) same pc codeS codeT (active s liveS) (active t liveT)
  have pathS := columns_run_path s selectS rfl
  have pathT := columns_run_path t selectT rfl
  have mode : mixColumnMode s = mixColumnMode t := by
    unfold mixColumnMode
    rw [show s.readReg64 .x2 = t.readReg64 .x2 from same.values 2#5 (by decide +kernel)]
  by_cases columns : mixColumnMode s = true
  · have enabled := mode.symm.trans columns
    have guardS := native_observed_fragment (routine := .mix) mix_columns_replay_bound.1 pc codeS (active s liveS)
    have guardT := native_observed_fragment (routine := .mix) mix_columns_replay_bound.1 (same.pc.symm.trans pc) codeT (active t liveT)
    have atBody : selectS.pc = CtrRoutine.mix.address base + 0x9c#64 := by
      change (runDecoded [skipFinalColumns] s).pc = _
      rw [skip_final_columns_effect, if_pos columns]
      change s.pc + 4#64 = _
      rw [pc, BitVec.add_assoc]; rfl
    rw [pathS, if_pos columns] at finishS ⊢
    rw [pathT, if_pos enabled] at finishT ⊢
    obtain ⟨body, out⟩ := observed_fragment_public (routine := .mix) mix_columns_replay_bound.2
      (by decide +kernel) (by decide +kernel) next atBody (guardS.keeps_code codeS) (guardT.keeps_code codeT) finishS finishT
    exact ⟨by simpa only [mixColumnEvents, if_pos columns, if_pos enabled] using congrArg₂ List.append guard body, out⟩
  · have disabled : mixColumnMode t ≠ true := mode ▸ columns
    rw [pathS, pathT, if_neg columns, if_neg disabled]
    exact ⟨by simpa only [mixColumnEvents, if_neg columns, if_neg disabled, List.append_nil] using guard, next⟩

end Crypto.AES128CTR.ARM64
