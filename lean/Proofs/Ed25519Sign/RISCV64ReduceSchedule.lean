import Proofs.Ed25519Sign.RISCV64ScalarSchedule
import Proofs.Ed25519Sign.RISCV64ChildStage

namespace Crypto.Ed25519.Sign.RISCV64.Reduce

open Crypto.RISCV64 (Addr CPU memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained Environment Run)
open Crypto.Ed25519.ScalarReduce.RISCV64
open private Invocation.run from Proofs.Ed25519ScalarReduce.RISCVEqual

set_option maxRecDepth 16000

theorem paired {base scopeA scopeB} (a b : Invocation base)
    (same : SamePublic a.cpu b.cpu)
    (insideA : Contained (scopeAt base a.cpu) scopeA) (insideB : Contained (scopeAt base b.cpu) scopeB)
    (placeA : SailPlacement base (scopeAt base a.cpu)) (placeB : SailPlacement base (scopeAt base b.cpu))
    (envA : Environment scopeA) (envB : Environment scopeB) (tickA tickB : Nat)
    (m n : Machine) (boardA : ScalarBoard m) (boardB : ScalarBoard n)
    (stateA : StateAgrees m a.cpu) (stateB : StateAgrees n b.cpu) :
    ∃ events nextA nextB u v,
      Run envA tickA m a.cpu events nextA u ∧ Run envB tickB n b.cpu events nextB v ∧
      StateAgrees nextA u ∧ StateAgrees nextB v ∧
      SystemRegistersAgree m nextA ∧ SystemRegistersAgree n nextB ∧
      Result a u ∧ Result b v ∧ Owned (scopeAt base a.cpu) events ∧ Owned (scopeAt base b.cpu) events ∧
      events.length = instructionCount := by
  let l := insideA.environment envA tickA
  let r := insideB.environment envB tickB
  let ea : a.SailEnvironment := ⟨⟨l.schedule, l.event, l.permitted⟩, m, boardA, stateA, placeA⟩
  let eb : b.SailEnvironment := ⟨⟨r.schedule, r.event, r.permitted⟩, n, boardB, stateB, placeB⟩
  obtain ⟨⟨u, nextA⟩, checkedA, valueA⟩ := Invocation.run a ea
  have pathA := checkedA.2.1
  have agreeA := checkedA.2.2.1
  have sysA := checkedA.2.2.2.1
  obtain ⟨⟨v, nextB⟩, checkedB, valueB⟩ := Invocation.run b eb
  have pathB := checkedB.2.1
  have agreeB := checkedB.2.2.1
  have sysB := checkedB.2.2.2.1
  have common := whole_trace_public a b same
  have runA : Run l 0 m a.cpu (trace a.cpu) nextA u := convertAES pathA
  have runB : Run r 0 n b.cpu (trace b.cpu) nextB v := convertAES pathB
  exact ⟨trace a.cpu, nextA, nextB, u, v,
    by simpa only [Nat.add_zero] using insideA.embed envA tickA runA,
    by simpa only [Nat.add_zero] using insideB.embed envB tickB (common.symm ▸ runB),
    agreeA, agreeB, sysA, sysB, valueA, valueB, a.borrowed_trace_ambient,
    common.symm ▸ b.borrowed_trace_ambient, trace_length _⟩

#print axioms paired

end Crypto.Ed25519.Sign.RISCV64.Reduce
