import Proofs.KzgFrFromBytes.X86Path

namespace Crypto.Kzg.FrFromBytes.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrFromDigest.X86_64 (observe stack locals nestedEntry)

def SamePublic {base : Val} (a b : Invocation base) : Prop :=
  stack a.cpu = stack b.cpu ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
  (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧
  a.cpu.mem.readSize .q (stack a.cpu) = b.cpu.mem.readSize .q (stack b.cpu) ∧
  digestAt (byteView a.cpu.mem) (a.cpu.regs.get .rsi) = digestAt (byteView b.cpu.mem) (b.cpu.regs.get .rsi)

theorem public_valid {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    a.valid ↔ b.valid := by
  unfold Invocation.valid
  rw [same.2.2.2.2]

private theorem entry_same {base : Val} {a b : Invocation base} (same : SamePublic a b)
    {x y : List Event}
    (one : observe (beforeTest ++ [test]) a.cpu = some x)
    (two : observe (beforeTest ++ [test]) b.cpu = some y) : x = y := by
  rw [observe_decision a, show a.cpu.regs.get .rsp = b.cpu.regs.get .rsp from same.1,
    show a.cpu.regs.get .rsi = b.cpu.regs.get .rsi from same.2.1] at one
  rw [observe_decision b] at two
  exact (Option.some.inj one).symm.trans (Option.some.inj two)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 5500000 in
theorem public_accept {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (hA : a.valid) (hB : b.valid)
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : List Event} (left : AcceptPath a a₀ a₁ a₂ a₃) (right : AcceptPath b b₀ b₁ b₂ b₃) :
    a₀ ++ a₁ ++ edgeEvents a.cpu ++ a₂ ++ a₃ = b₀ ++ b₁ ++ edgeEvents b.cpu ++ b₂ ++ b₃ := by
  have one := call_ready a hA
  have two := call_ready b hB
  have first := entry_same same (wrapper_observe left.entry) (wrapper_observe right.entry)
  have setupA := wrapper_observe left.setup
  have setupB := wrapper_observe right.setup
  rw [setup_observes _ (decision_live a), decision_pc, if_pos hA] at setupA
  rw [setup_observes _ (decision_live b), decision_pc, if_pos hB] at setupB
  have setup := (Option.some.inj setupA).symm.trans (Option.some.inj setupB)
  have spLocal : locals a.cpu = locals b.cpu := congrArg (· - 88#64) same.1
  have spNested : nestedEntry a.cpu = nestedEntry b.cpu := congrArg (· - 96#64) same.1
  have edge : edgeEvents a.cpu = edgeEvents b.cpu := by
    simp only [edgeEvents, prepared_pc a hA, prepared_pc b hB, prepared_stack, spLocal]
  have sameMul : Crypto.Kzg.FrMul.X86_64.PublicPointers (called a.cpu) (called b.cpu) :=
    ⟨one.stack.trans (spNested.trans two.stack.symm),
      one.destination.trans (same.2.2.1.trans two.destination.symm),
      one.left.trans (spLocal.trans two.left.symm), one.right.trans two.right.symm⟩
  have middle := left.child.observes.trans
    ((Crypto.Kzg.FrMul.X86_64.public_trace one.mul_inputs two.mul_inputs sameMul).trans right.child.observes.symm)
  have endA := wrapper_observe left.tail
  have endB := wrapper_observe right.tail
  rw [observe_parser_tail _ _ (by decide) one.mul_result.live, one.return_site, one.return_stack, spLocal] at endA
  rw [observe_parser_tail _ _ (by decide) two.mul_result.live, two.return_site, two.return_stack] at endB
  have last := (Option.some.inj endA).symm.trans (Option.some.inj endB)
  rw [first, setup, edge, middle, last]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 5500000 in
theorem public_reject {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (hA : ¬a.valid) (hB : ¬b.valid)
    {a₀ a₁ b₀ b₁ : List Event} (left : RejectPath a a₀ a₁) (right : RejectPath b b₀ b₁) :
    a₀ ++ a₁ = b₀ ++ b₁ := by
  have first := entry_same same (wrapper_observe left.entry) (wrapper_observe right.entry)
  have sA := (decision_reg a .rsp (by decide)).trans (loaded_stack a.cpu)
  have sB := (decision_reg b .rsp (by decide)).trans (loaded_stack b.cpu)
  have localSame : locals a.cpu = locals b.cpu := congrArg (· - 88#64) same.1
  have endA := wrapper_observe left.tail
  have endB := wrapper_observe right.tail
  rw [observe_parser_tail _ _ (by decide) (decision_live a), decision_pc, if_neg hA, sA, localSame] at endA
  rw [observe_parser_tail _ _ (by decide) (decision_live b), decision_pc, if_neg hB, sB] at endB
  have last := (Option.some.inj endA).symm.trans (Option.some.inj endB)
  rw [first, last]

end Crypto.Kzg.FrFromBytes.X86_64
