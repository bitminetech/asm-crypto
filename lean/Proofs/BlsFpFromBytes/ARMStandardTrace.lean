import Proofs.BlsFpFromBytes.ARMStandardPath
import Proofs.BlsFpFromBytes.ARMStandardTracePrefix
import Proofs.BlsFpFromBytes.ARMStandardTraceTail

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFpCanonical.ARM64 (locals)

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
    (a.valid ↔ b.valid)

theorem public_valid {base : Word} {a b : Invocation base} (same : SamePublic a b) :
    a.valid ↔ b.valid := same.2.2.2.2

private theorem public_multiply {base : Word} {a b : Invocation base} (same : SamePublic a b)
    (one : CallReady a) (two : CallReady b) :
    PublicRegisters (Crypto.BlsFpMul.ARM64.StandardTrace.publicArgs .entry) (called a.cpu) (called b.cpu) := by
  have stack := congrArg (· - 144#64) same.1
  refine ⟨one.code.trans two.code.symm, one.stack.trans (stack.trans two.stack.symm), ?_⟩
  intro i used
  simp [Crypto.BlsFpMul.ARM64.StandardTrace.publicArgs] at used
  rcases used with rfl | rfl | rfl | rfl
  · exact one.src.trans (stack.trans two.src.symm)
  · exact one.data.trans two.data.symm
  · exact one.dst.trans (same.2.2.1.trans two.dst.symm)
  · exact one.link.trans two.link.symm

private theorem entry_trace {base : Word} {a b : Invocation base} (same : SamePublic a b)
    {left right : List InstructionObservation}
    (pathA : Replay (codeImage base) a.cpu (beforeTest ++ [test]) left (decided a.cpu))
    (pathB : Replay (codeImage base) b.cpu (beforeTest ++ [test]) right (decided b.cpu)) : left = right := by
  rw [replay_observes pathA, replay_observes pathB, comparison_events a, comparison_events b,
    decision_pc a, decision_pc b, same.1]
  have source : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0 := same.2.1
  rw [source]
  by_cases valid : a.valid
  · rw [if_pos valid, if_pos ((public_valid same).mp valid)]
  · rw [if_neg valid, if_neg (fun accepts => valid ((public_valid same).mpr accepts))]

private theorem accepted_setup_trace {base : Word} {c : Invocation base} (valid : c.valid)
    {events : List InstructionObservation}
    (path : Replay (codeImage base) (decided c.cpu) validSetup events (prepared c.cpu)) :
    events = setupEvents (base + 116#64) (locals c.cpu) :=
  (replay_observes path).trans (setup_events c valid)

private theorem accepted_tail_summary {base : Word} {c : Invocation base} (ready : CallReady c) (valid : c.valid) :
    decodedEvents (tail 0) (multiplied c.cpu) =
      tailEvents (base + 144#64) (locals c.cpu) (c.cpu.readReg64 .lr) := by
  obtain ⟨words, memory, _, pc, stack, _⟩ := ready.multiply valid
  exact accepted_tail_events ready words memory stack pc

private theorem accepted_tail_trace {base : Word} {c : Invocation base} (ready : CallReady c) (valid : c.valid)
    {events : List InstructionObservation}
    (path : Replay (codeImage base) (multiplied c.cpu) (tail 0) events (finished c.cpu)) :
    events = tailEvents (base + 144#64) (locals c.cpu) (c.cpu.readReg64 .lr) :=
  (replay_observes path).trans (accepted_tail_summary ready valid)

private theorem setup_stack (s : State) : (setupState s).sp = s.sp := rfl

private theorem prepared_stack (s : State) : (prepared s).sp = locals s :=
  (setup_stack (decided s)).trans (decision_stack s)

private theorem accepted_edge_public {base : Word} {a b : Invocation base} (hA : a.valid) (hB : b.valid)
    (stack : locals a.cpu = locals b.cpu) :
    instructionObservation call (prepared a.cpu) = instructionObservation call (prepared b.cpu) := by
  have pc : (prepared a.cpu).pc = (prepared b.cpu).pc := (before_site a hA).trans (before_site b hB).symm
  have sp : (prepared a.cpu).sp = (prepared b.cpu).sp :=
    (prepared_stack a.cpu).trans (stack.trans (prepared_stack b.cpu).symm)
  exact call_observation_public (s := prepared a.cpu) (t := prepared b.cpu) _ pc sp

theorem public_accept {base : Word} {a b : Invocation base} (same : SamePublic a b)
    (hA : a.valid) (hB : b.valid)
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : List InstructionObservation}
    (left : AcceptPath a a₀ a₁ a₂ a₃) (right : AcceptPath b b₀ b₁ b₂ b₃) :
    a₀ ++ a₁ ++ [instructionObservation call (prepared a.cpu)] ++ a₂ ++ a₃ =
    b₀ ++ b₁ ++ [instructionObservation call (prepared b.cpu)] ++ b₂ ++ b₃ := by
  have one := call_ready a hA
  have two := call_ready b hB
  have stack : locals a.cpu = locals b.cpu := congrArg (· - 144#64) same.1
  have link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr := same.2.2.2.1
  have entry := entry_trace same left.entry right.entry
  have setup := (accepted_setup_trace hA left.prepare).trans
    ((congrArg (setupEvents (base + 116#64)) stack).trans (accepted_setup_trace hB right.prepare).symm)
  have edge := accepted_edge_public hA hB stack
  have body := Crypto.BlsFpMul.ARM64.StandardPublic.public_trace left.multiply right.multiply (public_multiply same one two)
  have suffix := (accepted_tail_trace one hA left.tail).trans
    ((congrArg₂ (tailEvents (base + 144#64)) stack link).trans (accepted_tail_trace two hB right.tail).symm)
  exact congrArg₂ List.append
    (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append entry setup) (congrArg List.singleton edge)) body)
    suffix

theorem public_reject {base : Word} {a b : Invocation base} (same : SamePublic a b)
    (hA : ¬ a.valid) (hB : ¬ b.valid)
    {a₀ a₁ b₀ b₁ : List InstructionObservation}
    (left : RejectPath a a₀ a₁) (right : RejectPath b b₀ b₁) :
    a₀ ++ a₁ = b₀ ++ b₁ := by
  have entry := entry_trace same left.entryEvents right.entryEvents
  have stack : locals a.cpu = locals b.cpu := congrArg (· - 144#64) same.1
  have last : a₁ = b₁ := by
    rw [replay_observes left.tail, replay_observes right.tail, rejected_tail_events a hA,
      rejected_tail_events b hB, stack, same.2.2.2.1]
  rw [entry, last]

end Crypto.BlsFpFromBytes.StandardARM64
