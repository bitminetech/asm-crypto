import Proofs.Ed25519Sign.RISCV64ScalarSchedule
import Proofs.Ed25519ScalarMul.RISCV64Ambient
import Proofs.Ed25519ScalarAdd.RISCV64Ambient

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained Environment Run)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 16000

namespace ScalarMultiply
open Crypto.Ed25519.ScalarMul.RISCV64
open Crypto.Ed25519.ScalarMul.RISCV64.Standard
open Crypto.Ed25519.ScalarMulImage.RISCV64 (instructions)
open Crypto.P256.ModMul.RISCV64 (initialRegisters)
open private scheduled from Proofs.Ed25519ScalarMul.RISCV64Ambient

theorem paired {base scopeA scopeB} (a b : Standard.Invocation base)
    (same : PublicFlow initialRegisters a.cpu b.cpu)
    (insideA : Contained (Standard.scope base a.cpu) scopeA) (insideB : Contained (Standard.scope base b.cpu) scopeB)
    (textA : ChunkCodePlacement instructions base a.cpu.mem) (textB : ChunkCodePlacement instructions base b.cpu.mem)
    (ramA : ∀ p, (Standard.scope base a.cpu).protected p → RAMWindow p 1)
    (ramB : ∀ p, (Standard.scope base b.cpu).protected p → RAMWindow p 1)
    (envA : Environment scopeA) (envB : Environment scopeB) (tickA tickB : Nat)
    (m n : Machine) (boardA : ScalarBoard m) (boardB : ScalarBoard n)
    (stateA : StateAgrees m a.cpu) (stateB : StateAgrees n b.cpu) :
    ∃ events nextA nextB u v,
      Run envA tickA m a.cpu events nextA u ∧ Run envB tickB n b.cpu events nextB v ∧
      StateAgrees nextA u ∧ StateAgrees nextB v ∧
      SystemRegistersAgree m nextA ∧ SystemRegistersAgree n nextB ∧
      Result a u ∧ Result b v ∧ Owned (Standard.scope base a.cpu) events ∧ Owned (Standard.scope base b.cpu) events ∧
      events.length ≤ program.length := by
  let l := insideA.environment envA tickA
  let r := insideB.environment envB tickB
  let ea : SailEnvironment a := ⟨⟨l.schedule, l.event, l.permitted⟩, m, boardA, stateA, textA, ramA⟩
  let eb : SailEnvironment b := ⟨⟨r.schedule, r.event, r.permitted⟩, n, boardB, stateB, textB, ramB⟩
  obtain ⟨u, eventsA, replayA, pathA, valueA, allowedA⟩ := scheduled a ea.legacy
  obtain ⟨v, eventsB, replayB, pathB, valueB, allowedB⟩ := scheduled b eb.legacy
  have common := replayA.observations_eq.trans ((public_trace same).trans replayB.observations_eq.symm)
  obtain ⟨nextA, actualA, agreeA, sysA⟩ := sailTransfer.realize ea pathA
  obtain ⟨nextB, actualB, agreeB, sysB⟩ := sailTransfer.realize eb pathB
  have runA : Run l 0 m a.cpu eventsA nextA u := convertPoly actualA
  have runB : Run r 0 n b.cpu eventsB nextB v := convertPoly actualB
  exact ⟨eventsA, nextA, nextB, u, v,
    by simpa only [Nat.add_zero] using insideA.embed envA tickA runA,
    by simpa only [Nat.add_zero] using insideB.embed envB tickB (common.symm ▸ runB),
    agreeA, agreeB, sysA, sysB, valueA, valueB, allowedA, common.symm ▸ allowedB, replayA.event_count.le⟩

#print axioms paired
end ScalarMultiply

namespace ScalarAddition
open Crypto.Ed25519.ScalarAdd.RISCV64
open Crypto.Ed25519.ScalarAdd.RISCV64.Standard
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open private scheduled recorded_accesses from Proofs.Ed25519ScalarAdd.RISCV64Ambient

theorem paired {size base scopeA scopeB} (a b : Standard.Invocation size base)
    (same : SameAddresses a.cpu b.cpu)
    (insideA : Contained (Standard.scopeAt size base a.cpu) scopeA) (insideB : Contained (Standard.scopeAt size base b.cpu) scopeB)
    (textA textB : RAMWindow base (byteLength instructions + 2))
    (ramA : ∀ p, (Standard.scopeAt size base a.cpu).protected p → RAMWindow p 1)
    (ramB : ∀ p, (Standard.scopeAt size base b.cpu).protected p → RAMWindow p 1)
    (envA : Environment scopeA) (envB : Environment scopeB) (tickA tickB : Nat)
    (m n : Machine) (boardA : ScalarBoard m) (boardB : ScalarBoard n)
    (stateA : StateAgrees m a.cpu) (stateB : StateAgrees n b.cpu) :
    ∃ events nextA nextB u v,
      Run envA tickA m a.cpu events nextA u ∧ Run envB tickB n b.cpu events nextB v ∧
      StateAgrees nextA u ∧ StateAgrees nextB v ∧
      SystemRegistersAgree m nextA ∧ SystemRegistersAgree n nextB ∧
      Result a u ∧ Result b v ∧ Owned (Standard.scopeAt size base a.cpu) events ∧ Owned (Standard.scopeAt size base b.cpu) events ∧
      events.length = code.length := by
  let l := insideA.environment envA tickA
  let r := insideB.environment envB tickB
  let ea : SailEnvironment a := ⟨⟨l.schedule, l.event, l.permitted⟩, m, boardA, stateA, textA, ramA⟩
  let eb : SailEnvironment b := ⟨⟨r.schedule, r.event, r.permitted⟩, n, boardB, stateB, textB, ramB⟩
  obtain ⟨u, pathA, valueA, allowedA⟩ := scheduled a ea.legacy
  obtain ⟨v, pathB, valueB, allowedB⟩ := scheduled b eb.legacy
  have common := public_trace same
  obtain ⟨nextA, actualA, agreeA, sysA⟩ := (Standard.sailTransfer size).realize ea pathA (recorded_accesses a allowedA)
  obtain ⟨nextB, actualB, agreeB, sysB⟩ := (Standard.sailTransfer size).realize eb pathB (recorded_accesses b allowedB)
  have runA : Run l 0 m a.cpu (observations code a.cpu) nextA u := convertAES actualA
  have runB : Run r 0 n b.cpu (observations code b.cpu) nextB v := convertAES actualB
  exact ⟨observations code a.cpu, nextA, nextB, u, v,
    by simpa only [Nat.add_zero] using insideA.embed envA tickA runA,
    by simpa only [Nat.add_zero] using insideB.embed envB tickB (common.symm ▸ runB),
    agreeA, agreeB, sysA, sysB, valueA, valueB, allowedA, common.symm ▸ allowedB, observations_length _ _⟩

#print axioms paired
end ScalarAddition

end Crypto.Ed25519.Sign.RISCV64
