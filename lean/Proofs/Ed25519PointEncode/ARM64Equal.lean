import Proofs.Ed25519PointEncode.ARM64WrapperPaired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (frameMem)

private theorem composeCells {f : Word → Prop} {a b c : Arm64.Memory} (ab : SameCellsOn f a b)
    (bc : SameCellsOn f b c) : SameCellsOn f a c := fun p h => (ab p h).trans (bc p h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem serialPaired {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d) :
    ∃ outC outD seen, NativePath base (stationary (borrow base c.cpu)) 0 c.cpu seen outC ∧
      NativePath base (stationary (borrow base d.cpu)) 0 d.cpu seen outD ∧
      outC.status = .Running ∧ outD.status = .Running ∧
      (∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ seen, CallAccess (borrow base d.cpu) (observedAccessEvent e)) := by
  obtain ⟨setup, aC, aD, saC, saD⟩ := callerPrefixPaired sameInputs 0
  obtain ⟨_, _, inverse, bC, bD, preMxC, preMxD, sbC, sbD, pbC, pbD⟩ :=
    powerNativePaired sameInputs (0 + setup.length)
  let throughPower := setup ++ inverse
  obtain ⟨_, _, mx, ccC, ccD, preMyC, preMyD, pcC, pcD, scC, scD⟩ :=
    multiplyPaired sameInputs true preMxC preMxD (0 + throughPower.length)
  let throughMx := throughPower ++ mx
  obtain ⟨_, _, my, dC, dD, preFxC, preFxD, pdC, pdD, sdC, sdD⟩ :=
    multiplyPaired sameInputs false preMyC preMyD (0 + throughMx.length)
  let throughMy := throughMx ++ my
  obtain ⟨_, _, fx, eC, eD, preFyC, preFyD, zeroFxC, zeroFxD, peC, peD, seC, seD⟩ :=
    freezePaired sameInputs true preFxC preFxD (0 + throughMy.length)
  let throughFx := throughMy ++ fx
  obtain ⟨_, _, fy, fC, fD, preStoreC, preStoreD, zeroC, zeroD, pfC, pfD, sfC, sfD⟩ :=
    freezePaired sameInputs false preFyC preFyD (0 + throughFx.length)
  let throughFy := throughFx ++ fy
  have cp (q : Invocation base) : SameCellsOn (saveRegion q.cpu).Contains (powerEntry q.cpu).mem
      (frameMem q.cpu 96#64) :=
    fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) (powerEntry_arguments q).memory
  have savedC := composeCells pfC (composeCells peC (composeCells pdC (composeCells pcC (composeCells pbC (cp c)))))
  have savedD := composeCells pfD (composeCells peD (composeCells pdD (composeCells pcD (composeCells pbD (cp d)))))
  obtain ⟨stored, gC, gD, sgC, sgD⟩ := storePaired sameInputs preStoreC preStoreD (0 + throughFy.length)
  let throughStore := throughFy ++ stored
  obtain ⟨_, hC, hD, shC, shD⟩ :=
    returnPaired sameInputs preStoreC preStoreD savedC savedD (0 + throughStore.length)
  have pathC := ((((((aC.append bC).append ccC).append dC).append eC).append fC).append gC).append hC
  have pathD := ((((((aD.append bD).append ccD).append dD).append eD).append fD).append gD).append hD
  have ownedC := ownership_append (ownership_append (ownership_append (ownership_append
    (ownership_append (ownership_append (ownership_append saC sbC) scC) sdC) seC) sfC) sgC) shC
  have ownedD := ownership_append (ownership_append (ownership_append (ownership_append
    (ownership_append (ownership_append (ownership_append saD sbD) scD) sdD) seD) sfD) sgD) shD
  exact ⟨_, _, _, pathC, pathD, (returnRegisters preStoreC savedC zeroC).2.1,
    (returnRegisters preStoreD savedD zeroD).2.1, ownedC, ownedD⟩

theorem actualPaired {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d)
    (envC : BorrowEnvironment (borrow base c.cpu) (fun _ => True))
    (envD : BorrowEnvironment (borrow base d.cpu) (fun _ => True)) :
    ∃ outC outD seen, NativePath base envC 0 c.cpu seen outC ∧ NativePath base envD 0 d.cpu seen outD := by
  obtain ⟨_, _, seen, serialC, serialD, liveC, liveD, ownC, ownD⟩ := serialPaired sameInputs
  obtain ⟨outC, runC, _, _⟩ := serialC.rebase liveC ownC envC c.cpu rfl (fun _ _ => rfl)
  obtain ⟨outD, runD, _, _⟩ := serialD.rebase liveD ownD envD d.cpu rfl (fun _ _ => rfl)
  exact ⟨outC, outD, seen, runC, runD⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := fun {base} c => BorrowEnvironment (borrow base c.cpu) (fun _ => True)
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => borrow base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := ReferenceResult
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => NativePath base env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    NativePath base env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace crypto_ed25519_point_encode

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, run, count, value, grants⟩ := actual_reference c env
    exact ⟨out, events, run, count, value, fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ grants e seen⟩
  · intro base c d envC envD sameInputs profile
    obtain ⟨outC, outD, events, runC, runD⟩ := actualPaired sameInputs envC envD
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

end crypto_ed25519_point_encode

end Crypto.Ed25519.PointEncode.ARM64
