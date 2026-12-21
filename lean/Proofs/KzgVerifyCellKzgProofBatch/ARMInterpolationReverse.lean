import Proofs.KzgVerifyCellKzgProofBatch.ARMInterpolationRun
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeSerial
import Proofs.KzgFft.ARMReverse

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 40000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
open Crypto.Baseline (BorrowScope Address)
open Crypto.ARM64.Imported (InstructionObservation BorrowEnvironment)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs (stationary serial)
open Crypto.KzgBitReversal.ARM64 (FramedExecution reversal_result)
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {base : Address} {s t : State} {e f : List InstructionObservation}

theorem sameReversal {prog : Arm64.Program} {sc : BorrowScope}
    {env : BorrowEnvironment sc (fun _ => True)} {tick : Nat} {x y : Machine}
    (quiet : ∀ i state, env.advance i state = state)
    (exec : FramedExecution prog env tick x e y)
    (path : LinkedExecution (fun _ : Unit => prog) x.cpu f t) (size : e.length = f.length) :
    y.cpu = t := by
  induction exec generalizing f with
  | nil =>
    cases path with
    | nil => rfl
    | step => simp at size
  | @step tick state out op rest _ _ fetch _ _ _ ih =>
    cases path with
    | nil => simp at size
    | @step _ _ other _ tail _ _ _ loaded more =>
      rw [quiet] at fetch
      have eq : other = op := Option.some.inj (loaded.symm.trans fetch)
      subst other
      simp only [List.length_cons,Nat.succ.injEq] at size
      apply ih _ size
      rw [quiet]
      exact more

theorem embed {I : Type} {source : I → Arm64.Program} (select : I → Code)
    (link : ∀ i, source i = imageAt base (select i))
    (path : LinkedExecution source s e t) : LinkedExecution (imageAt base) s e t := by
  induction path with
  | nil s live => exact .nil _ live
  | @step _ _ _ r _ ok live site fetch _ ih =>
    rw [link r] at site fetch
    exact .step (routine := select r) ok live site fetch ih

theorem reverseSerial {sc : BorrowScope} {env : BorrowEnvironment sc (fun _ => True)}
    {tick : Nat} {fp : BitVec 32}
    (call : Crypto.KzgBitReversal.ARM64.Invocation (reversalBase base))
    (cpu : call.cpu = s) (trace : e = Crypto.KzgBitReversal.ARM64.physicalTrace call)
    (quiet : ∀ i state, env.advance i state = state)
    (exec : FramedExecution (imageAt base .reversal) env tick ⟨s,fp⟩ e ⟨t,fp⟩) :
    LinkedExecution (imageAt base) s e t := by
  obtain ⟨out,path,_⟩ := reversal_result call (imageAt := fun _ : Unit => imageAt base .reversal)
    (r := ()) rfl
  rw [cpu,← trace] at path
  have eq : t = out := sameReversal quiet exec path rfl
  rw [eq]
  exact embed (fun _ => .reversal) (fun _ => rfl) path

#print axioms sameReversal
#print axioms embed
#print axioms reverseSerial
end Crypto.Kzg.Interpolate.ARM64
