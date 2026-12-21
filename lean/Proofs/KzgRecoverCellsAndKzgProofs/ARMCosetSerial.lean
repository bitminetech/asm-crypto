import Proofs.KzgRecoverCellsAndKzgProofs.ARMCosetRun

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Cosets
open Arm64 (State)
open Crypto.Baseline (Address BorrowScope)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.CosetFft.ARM64
open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs (stationary serial)
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {base : Address} {s t u : State} {e : Trace} {tick : Nat}
  {sc : BorrowScope} {x y : Machine}

theorem embed {I : Type} {source : I → Arm64.Program} (select : I → Code)
    (link : ∀ i, source i = imageAt base (select i))
    (path : LinkedExecution source s e t) : LinkedExecution (imageAt base) s e t := by
  induction path with
  | nil s live => exact .nil _ live
  | @step _ _ _ r _ ok live site fetch _ ih =>
    rw [link r] at site fetch
    exact .step (routine := select r) ok live site fetch ih

theorem power {I : Type} {images : I → Arm64.Program}
    (p : FrPow.ARM64.FramedSchedule images (stationary sc) FrPow.ARM64.modelStep
      (FrPow.ARM64.modelEnvironment (stationary sc)) tick x e y)
    (live : y.cpu.status = .Running) : LinkedExecution images x.cpu e y.cpu := by
  induction p with
  | nil => exact .nil _ live
  | @cons tick before after out op routine tail allow ambient status site fetch _ model _ _ ih =>
    have next := ih live
    rw [model] at next
    exact .step (routine := routine) allow status site fetch next

theorem fourier {images : Crypto.Kzg.Fft.ARM64.Part → Arm64.Program}
    (p : Fft.ARM64.FramedSchedule images (stationary sc) Fft.ARM64.modelStep
      (Fft.ARM64.modelEnvironment (stationary sc)) tick x e y)
    (live : y.cpu.status = .Running) : LinkedExecution images x.cpu e y.cpu := by
  induction p with
  | nil => exact .nil _ live
  | @cons tick before after out op routine tail allow ambient status site fetch _ model _ _ ih =>
    have next := ih live
    rw [model] at next
    exact .step (routine := routine) allow status site fetch next

theorem wrapper (p : Wrap (base := base) (s := u) (stationary _) tick s e t)
    (live : t.status = .Running) : LinkedExecution (imageAt base) s e t := by
  induction p with
  | one step => exact serial step.path live
  | join _ _ left right =>
    have last := right live
    exact (left last.first_running).append last

theorem phase {sh : Bool} {m : BitVec 32}
    (p : Native (base := base) (s := u) (stationary _) m tick s sh e t)
    (live : t.status = .Running) : LinkedExecution (imageAt base) s e t := by
  unfold Native at p
  split at p
  · exact embed Code.shift (fun _ => rfl) (power p live)
  · exact embed Code.transform (fun _ => rfl) (fourier p live)

theorem linked {a : Call base} (h : Run a e t) : LinkedExecution (imageAt base) a.cpu e t := by
  cases h.native.execution with
  | phases first one mid two last =>
    have z := wrapper last h.native.result.live
    have y := phase two z.first_running
    have x := wrapper mid y.first_running
    have w := phase one x.first_running
    exact ((((wrapper first w.first_running).append w).append x).append y).append z

#print axioms embed
#print axioms power
#print axioms fourier
#print axioms wrapper
#print axioms phase
#print axioms linked
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Cosets
