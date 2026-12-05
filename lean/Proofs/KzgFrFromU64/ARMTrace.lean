import Proofs.KzgFrFromU64.ARMPath
import Proofs.KzgFrFromU64.ARMTracePrefix
import Proofs.KzgFrFromU64.ARMTraceSuffix

namespace Crypto.Kzg.FrFromU64.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.Poly1305.ARM64 (Replay)

private theorem replay_observes {image : Arm64.Program} {ops : List Arm64.Instr} {s out : State}
    {events : List InstructionObservation} (path : Replay image s ops events out) :
    events = decodedEvents ops s := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih =>
    rw [decodedEvents, ih]
    rfl

def SamePublic {base : Word} {nativeScope otherScope : State → Crypto.Baseline.BorrowScope} (a : Invocation base nativeScope) (b : Invocation base otherScope) : Prop :=
  a.cpu.sp = b.cpu.sp ∧
  (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

private theorem public_multiply {base : Word} {nativeScope otherScope : State → Crypto.Baseline.BorrowScope} {a : Invocation base nativeScope} {b : Invocation base otherScope} (same : SamePublic a b)
    (one : CallReady a) (two : CallReady b) :
    PublicRegisters (Crypto.Kzg.FrMul.ARM64.publicArgs false) (called a.cpu) (called b.cpu) := by
  have stack := congrArg (· - 128#64) same.1
  refine ⟨one.code.trans two.code.symm, one.stack.trans (stack.trans two.stack.symm), ?_⟩
  intro i used
  simp [Crypto.Kzg.FrMul.ARM64.publicArgs] at used
  rcases used with rfl | rfl | rfl | rfl
  · exact one.dst.trans (same.2.1.trans two.dst.symm)
  · exact one.src.trans (stack.trans two.src.symm)
  · exact one.data.trans two.data.symm
  · exact one.link.trans two.link.symm

theorem public_trace {base : Word} {nativeScope otherScope : State → Crypto.Baseline.BorrowScope} {a : Invocation base nativeScope} {b : Invocation base otherScope} (same : SamePublic a b)
    {a₀ a₁ a₂ b₀ b₁ b₂ : List InstructionObservation}
    (left : Path a a₀ a₁ a₂) (right : Path b b₀ b₁ b₂) :
    a₀ ++ [instructionObservation call (entered a.cpu)] ++ a₁ ++ a₂ =
    b₀ ++ [instructionObservation call (entered b.cpu)] ++ b₁ ++ b₂ := by
  have one := call_ready a
  have two := call_ready b
  have stack : locals a.cpu = locals b.cpu := congrArg (· - 128#64) same.1
  have entry : a₀ = b₀ := by
    rw [replay_observes left.entry, replay_observes right.entry, prefix_events a, prefix_events b, same.1]
  have edge : instructionObservation call (entered a.cpu) = instructionObservation call (entered b.cpu) :=
    call_observation_public _ ((before_site a).trans (before_site b).symm)
      ((entered_result a.cpu).stack.trans (stack.trans (entered_result b.cpu).stack.symm))
  have body : a₁ = b₁ :=
    Crypto.Kzg.FrMul.ARM64.public_trace left.multiply right.multiply (public_multiply same one two)
  obtain ⟨outputA, memoryA, _, pcA, _⟩ := one.multiply
  obtain ⟨outputB, memoryB, _, pcB, _⟩ := two.multiply
  have tail : a₂ = b₂ := by
    rw [replay_observes left.tail, replay_observes right.tail, suffix_events one outputA memoryA pcA,
      suffix_events two outputB memoryB pcB, stack, same.2.2]
  rw [entry, edge, body, tail]

end Crypto.Kzg.FrFromU64.ARM64
