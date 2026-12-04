import Proofs.KzgFrFromBytes.ARMPath
import Proofs.KzgFrFromBytes.ARMTracePrefix
import Proofs.KzgFrFromBytes.ARMTraceTail

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrFromDigest.ARM64 (locals)

private theorem replay_observes {image : Arm64.Program} {ops : List Arm64.Instr} {s out : State}
    {events : List InstructionObservation} (path : Replay image s ops events out) :
    events = decodedEvents ops s := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih =>
    rw [decodedEvents, ih]
    rfl

def SamePublic {base : Word} (a b : Invocation base) : Prop :=
  a.cpu.sp = b.cpu.sp ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
  (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr ∧
    digestAt a.cpu.mem (a.cpu.readReg64 .x1) = digestAt b.cpu.mem (b.cpu.readReg64 .x1)

theorem public_valid {base : Word} {a b : Invocation base} (same : SamePublic a b) :
    a.valid ↔ b.valid := by
  unfold Invocation.valid
  rw [same.2.2.2.2]

private theorem public_multiply {base : Word} {a b : Invocation base} (same : SamePublic a b)
    (one : CallReady a) (two : CallReady b) :
    PublicRegisters (Crypto.Kzg.FrMul.ARM64.publicArgs false) (called a.cpu) (called b.cpu) := by
  have stack := congrArg (· - 128#64) same.1
  refine ⟨one.code.trans two.code.symm, one.stack.trans (stack.trans two.stack.symm), ?_⟩
  intro i used
  simp [Crypto.Kzg.FrMul.ARM64.publicArgs] at used
  rcases used with rfl | rfl | rfl | rfl
  · exact one.dst.trans (same.2.2.1.trans two.dst.symm)
  · exact one.src.trans (stack.trans two.src.symm)
  · exact one.data.trans two.data.symm
  · exact one.link.trans two.link.symm

private theorem entry_trace {base : Word} {a b : Invocation base} (same : SamePublic a b)
    {left right : List InstructionObservation}
    (pathA : Replay (codeImage base) a.cpu (beforeTest ++ [test]) left (decided a.cpu))
    (pathB : Replay (codeImage base) b.cpu (beforeTest ++ [test]) right (decided b.cpu)) : left = right := by
  rw [replay_observes pathA, replay_observes pathB, comparison_events a, comparison_events b,
    decision_pc a, decision_pc b, same.1]
  have source : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1 := same.2.1
  rw [source]
  by_cases valid : a.valid
  · rw [if_pos valid, if_pos ((public_valid same).mp valid)]
  · rw [if_neg valid, if_neg (fun accepts => valid ((public_valid same).mpr accepts))]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem public_accept {base : Word} {a b : Invocation base} (same : SamePublic a b)
    (hA : a.valid) (hB : b.valid)
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : List InstructionObservation}
    (left : AcceptPath a a₀ a₁ a₂ a₃) (right : AcceptPath b b₀ b₁ b₂ b₃) :
    a₀ ++ a₁ ++ [instructionObservation call (prepared a.cpu)] ++ a₂ ++ a₃ =
    b₀ ++ b₁ ++ [instructionObservation call (prepared b.cpu)] ++ b₂ ++ b₃ := by
  have one := call_ready a hA
  have two := call_ready b hB
  have stack : locals a.cpu = locals b.cpu := congrArg (· - 128#64) same.1
  have entry := entry_trace same left.entry right.entry
  have setup : a₁ = b₁ := by
    rw [replay_observes left.prepare, replay_observes right.prepare, setup_events a hA, setup_events b hB, stack]
  have stackA : (prepared a.cpu).sp = locals a.cpu := decision_stack a.cpu
  have stackB : (prepared b.cpu).sp = locals b.cpu := decision_stack b.cpu
  have edge : instructionObservation call (prepared a.cpu) = instructionObservation call (prepared b.cpu) :=
    call_observation_public _ ((before_site a hA).trans (before_site b hB).symm)
      (stackA.trans (stack.trans stackB.symm))
  have body : a₂ = b₂ :=
    Crypto.Kzg.FrMul.ARM64.public_trace left.multiply right.multiply (public_multiply same one two)
  obtain ⟨outputA, memoryA, _, pcA, _⟩ := one.multiply
  obtain ⟨outputB, memoryB, _, pcB, _⟩ := two.multiply
  have last : a₃ = b₃ := by
    rw [replay_observes left.tail, replay_observes right.tail,
      accepted_tail_events one outputA memoryA pcA, accepted_tail_events two outputB memoryB pcB,
      stack, same.2.2.2.1]
  rw [entry, setup, edge, body, last]

theorem public_reject {base : Word} {a b : Invocation base} (same : SamePublic a b)
    (hA : ¬ a.valid) (hB : ¬ b.valid)
    {a₀ a₁ b₀ b₁ : List InstructionObservation}
    (left : RejectPath a a₀ a₁) (right : RejectPath b b₀ b₁) :
    a₀ ++ a₁ = b₀ ++ b₁ := by
  have entry := entry_trace same left.entryEvents right.entryEvents
  have stack : locals a.cpu = locals b.cpu := congrArg (· - 128#64) same.1
  have last : a₁ = b₁ := by
    rw [replay_observes left.tail, replay_observes right.tail, rejected_tail_events a hA,
      rejected_tail_events b hB, stack, same.2.2.2.1]
  rw [entry, last]

end Crypto.Kzg.FrFromBytes.ARM64
