import Proofs.KzgFft.Loop

set_option autoImplicit false
namespace Crypto.Kzg.Fft.Loop
open EthLib.Cryptography.Kzg (fftStage)

variable {k : Nat} {S E : Type} {L : Loop k S E}

def stageBudget (k a : Nat) := a * (2^k/2 + 2) + 1
def loopBudget (k : Nat) := stageBudget k k + (1 + 2^k)

theorem Steps.outer (steps : L.Steps) {d a : Nat} {s : S} {x : Samples k}
    (total : d+a = k) (entry : L.atPhase s (.guard d (2^a/2))) (input : L.Holds s x) :
    ∃ t, L.Run s t (stageBudget k a) ∧ L.atPhase t .mode ∧
      L.Holds t (fun b => remaining (table (L.roots b) L.inverse) (x b) total) := by
  induction a generalizing d s x with
  | zero =>
    rw [show d = k by omega] at entry
    obtain ⟨t,path,mode,fixed⟩ := steps.finish entry
    exact ⟨t,path.weaken (by simp [stageBudget]),mode,by
      simpa only [remaining_done] using input.move fixed⟩
  | succ a ih =>
    have size := stageSize total
    have half := half_count total
    rw [Nat.pow_succ',Nat.mul_div_cancel_left _ (by decide)] at entry
    obtain ⟨t,path,first,fixed⟩ := steps.openStage entry (Nat.two_pow_pos _)
    have hj : 0 < 2^a * 2^d := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have start : L.Stage t x size 0 := fun b => ((input.move fixed) b).start _ _
    obtain ⟨u,body,done,out⟩ := steps.inner size hj first start
    obtain ⟨v,advance,more,preserved⟩ := steps.advance done
    obtain ⟨w,last,mode,final⟩ := ih (show d+1+a = k by omega) more (out.move preserved)
    refine ⟨w,(((path.thenRun body).thenRun advance).thenRun last).weaken ?_,mode,?_⟩
    · unfold stageBudget
      rw [Nat.succ_mul,half]
      omega
    · intro b
      dsimp only
      rw [remaining_next _ _ total]
      exact final b

theorem Steps.scaleAll (steps : L.Steps) {s : S} {j : Nat} {x : Samples k}
    (hj : j < 2^k) (entry : L.atPhase s (.normalize j)) (input : L.Scaling s x j) :
    ∃ t, L.Run s t (2^k-j) ∧ L.atPhase t .done ∧
      L.Holds t (fun b => normalize (x b) true) := by
  obtain ⟨t,path,after,part⟩ := steps.scale hj entry input
  rw [nextScale] at after
  split at after
  next more =>
    obtain ⟨u,rest,done,out⟩ := steps.scaleAll more after part
    exact ⟨u,(path.thenRun rest).weaken (by omega),done,out⟩
  next last =>
    rw [show j+1 = 2^k by omega] at part
    exact ⟨t,path.weaken (by omega),after,fun b => (part b).finish⟩
termination_by 2^k-j

theorem Steps.complete (steps : L.Steps) {s : S} {x : Samples k}
    (entry : L.atPhase s (.guard 0 (2^k/2))) (input : L.Holds s (fun b => permute (x b))) :
    ∃ t, L.Run s t (loopBudget k) ∧ L.atPhase t .done ∧
      L.Holds t (fun b => transform (x b) (L.roots b) L.inverse) := by
  obtain ⟨t,path,mode,stage⟩ := steps.outer (Nat.zero_add k) entry input
  let y : Samples k := fun b => remaining (table (L.roots b) L.inverse) (permute (x b)) (Nat.zero_add k)
  change L.Holds t y at stage
  change ∃ t, L.Run s t (loopBudget k) ∧ L.atPhase t .done ∧
      L.Holds t (fun b => normalize (y b) L.inverse)
  cases inv : L.inverse with
  | false =>
    obtain ⟨u,exit,done,fixed⟩ := steps.forward mode inv
    exact ⟨u,(path.thenRun exit).weaken (by unfold loopBudget;exact Nat.add_le_add (Nat.le_refl _) (Nat.le_add_right _ _)),done,stage.move fixed⟩
  | true =>
    obtain ⟨u,init,first,fixed⟩ := steps.backward mode inv
    have start : L.Scaling u y 0 := fun b => ((stage.move fixed) b).normalize_start
    obtain ⟨v,rest,done,out⟩ := steps.scaleAll (Nat.two_pow_pos _) first start
    exact ⟨v,path.thenRun (init.thenRun rest),done,out⟩

#print axioms Steps.complete
end Crypto.Kzg.Fft.Loop
