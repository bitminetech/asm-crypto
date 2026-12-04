import Proofs.X25519.RISCV64Outcome
import Proofs.X25519.RISCV64SailStep

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (CodeLoaded)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Invert.RISCV64 (instruction)
open Crypto.Ed25519.Freeze.RISCV64 (outputWords)
open EthLib.Base.ByteOrder (ofLE)

theorem zeroBranchDecodes : decodeAt 630 = some (extend skipOutput) := by decide +kernel

theorem sail_zero_branch {base : Addr} {s : CPU} {m : Machine}
    {scalar coordinate : FieldElement}
    (pc : s.pc = base + 630#64)
    (aligned : s.pc.toNat % 2 = 0)
    (code : CodeLoaded (fun address => UInt8.ofBitVec (s.mem.read8 address)) base instructions)
    (placed : ChunkCodePlacement instructions base s.mem)
    (board : ScalarBoard m) (view : StateAgrees m s)
    (grants : OperandMemory s ((extend skipOutput).accesses s))
    (zero : s.reg 5 = 0#64 ↔ referenceStatus scalar coordinate = .zero) :
    ∃ next ast, decodeFetched m (instructionBits s.mem s.pc) = some (4, .ok ast m) ∧
      instruction (4, ast) = some (extend skipOutput) ∧
      stepScalar.run m = .ok (some ast) next ∧
      StateAgrees next {s with pc := if referenceStatus scalar coordinate = .zero then s.pc + 22 else s.pc + 4} ∧
      SystemRegistersAgree m next := by
  obtain ⟨site⟩ := parsed_site zeroBranchDecodes
  obtain ⟨next, ast, decoded, projected, stepped, related, sameSystem⟩ :=
    linked_sail_step site pc aligned code placed board view grants
  have nativePC : (extend skipOutput).step s =
      {s with pc := if referenceStatus scalar coordinate = .zero then s.pc + 22 else s.pc + 4} := by
    change skipOutput.step s = _
    rw [skipOutput_effect]
    by_cases empty : s.reg 5 = 0#64
    · simp only [if_pos empty, if_pos (zero.mp empty)]
    · have other : referenceStatus scalar coordinate ≠ .zero := fun h => empty (zero.mpr h)
      simp only [if_neg empty, if_neg other]
  exact ⟨next, ast, decoded, projected, stepped, nativePC ▸ related, sameSystem⟩

/-- The three ORs reduce the canonical four words to
exactly the status allowed by the functional contract. -/
theorem canonical_probe_status {scalar coordinate : FieldElement} {s : CPU}
    (correct : ofLE (outputWords s).bytes = sharedCoordinate scalar coordinate) :
    (Crypto.Poly1305.RISCV64.execute computeProbe s).reg 5 = 0#64 ↔
      referenceStatus scalar coordinate = .zero := by
  rw [(computeProbe_effect s).1, zeroProbe_eq_zero, correct, referenceStatus_zero_iff]

end Crypto.X25519.Ladder.RISCV64
