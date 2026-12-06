import Proofs.BlsG2Add.ARMOutputLoop
import Proofs.BlsG2Add.ARMWindows
import Proofs.AES128CTR.ARM64PublicFragment

set_option autoImplicit false
set_option maxRecDepth 19000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted run_append)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment needsFlags)

def cycle : List Instr := selectCycle ++ [loopBack]

inductive SelectRoute (base : Word) (initial : State) : Nat → List InstructionObservation → Prop where
  | nil : SelectRoute base initial 0 []
  | snoc {n : Nat} {head tail : List InstructionObservation} (rest : SelectRoute base initial n head)
      (one : Replay (Image.wrapper.program base) (selectedStates initial n) cycle tail
        (selectedStates initial (n+1))) :
      SelectRoute base initial (n+1) (head ++ tail)

theorem path_selection {base : Word} {s : State} (ready : SelectionReady s)
    (position : s.pc = base+1148#64) (live : s.status = .Running) (code : ImagesLoaded base s)
    (n : Nat) (fits : n ≤ 36) :
    ∃ events, LinkedExecution base s events (selectedStates s n) ∧ SelectRoute base s n events := by
  induction n with
  | zero => exact ⟨[],.nil _ live,.nil⟩
  | succ n ih =>
    obtain ⟨earlier,before,route⟩ := ih (by omega)
    have start := selection_prefix s ready n (by omega)
    have final := selection_prefix s ready (n+1) fits
    have loc : (selectedStates s n).pc = base+1148#64 := by
      rw [start.pc,position,if_neg (by omega : n ≠ 36),BitVec.add_zero]
    have running : (runDecoded cycle (selectedStates s n)).status = .Running := by
      rw [show runDecoded cycle (selectedStates s n) = selectedStates s (n+1) from by
        simp only [cycle,run_append,selectedStates,runDecoded,Crypto.ChaCha20.ARM64.execute],final.live,live]
    have exactCode := selector_replay_sites.2.2.2.1
    obtain ⟨later,part⟩ := fragment_replay exactCode loc (Crypto.ARM64.Linked.LinkedExecution.keeps_code before (code .wrapper)) running
    have one : Replay (Image.wrapper.program base) (selectedStates s n) cycle later (selectedStates s (n+1)) := by
      simpa only [cycle,run_append,selectedStates,runDecoded,Crypto.ChaCha20.ARM64.execute] using part
    exact ⟨earlier ++ later,before.append (replay_linked (routine := .wrapper) one (checkStraightLine_permitted exactCode)),
      .snoc route one⟩

private theorem loop_public {s t : State} (a : SelectionReady s) (b : SelectionReady t)
    (matching : PublicRegisters [13,19,20,21,26,27] s t) (n : Nat) (fits : n ≤ 36) :
    PublicRegisters [13,19,20,21,26,27] (selectedStates s n) (selectedStates t n) := by
  have ha := selection_prefix s a n fits
  have hb := selection_prefix t b n fits
  refine ⟨?_,ha.stack.trans (matching.stack.trans hb.stack.symm),?_⟩
  · rw [ha.pc,hb.pc,matching.pc]
  · intro r held
    simp only [List.mem_cons,List.not_mem_nil,or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha.index.trans hb.index.symm
    · exact (ha.stable .x19 (by simp [stableRegisters])).trans
        ((matching.values _ (by decide)).trans (hb.stable .x19 (by simp [stableRegisters])).symm)
    · exact (ha.stable .x20 (by simp [stableRegisters])).trans
        ((matching.values _ (by decide)).trans (hb.stable .x20 (by simp [stableRegisters])).symm)
    · exact (ha.stable .x21 (by simp [stableRegisters])).trans
        ((matching.values _ (by decide)).trans (hb.stable .x21 (by simp [stableRegisters])).symm)
    · exact (ha.stable .x26 (by simp [stableRegisters])).trans
        ((matching.values _ (by decide)).trans (hb.stable .x26 (by simp [stableRegisters])).symm)
    · exact (ha.stable .x27 (by simp [stableRegisters])).trans
        ((matching.values _ (by decide)).trans (hb.stable .x27 (by simp [stableRegisters])).symm)

theorem selection_public {base : Word} {s t : State} {n : Nat} {left right : List InstructionObservation}
    (a : SelectionReady s) (b : SelectionReady t) (fits : n ≤ 36)
    (matching : PublicRegisters [13,19,20,21,26,27] s t)
    (walkS : SelectRoute base s n left) (walkT : SelectRoute base t n right) : left = right := by
  induction walkS generalizing right with
  | nil => cases walkT; rfl
  | @snoc k _ _ _ one ih =>
    cases walkT with
    | snoc earlier temp =>
      have eq := ih (by omega) earlier
      have same := loop_public a b matching k (by omega)
      have flags : needsFlags cycle = false := by decide +kernel
      have last := (replay_public one temp same (fun h => by rw [flags] at h; cases h) (by decide +kernel)).1
      rw [eq,last]

end Crypto.BlsG2Add.ARM64
