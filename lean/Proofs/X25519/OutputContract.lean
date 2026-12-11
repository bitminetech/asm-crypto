import Proofs.X25519.ARM64Outcome
import Proofs.X25519.X86Outcome
import Proofs.X25519.RISCV64Outcome
import Proofs.X25519Invert.ARM64Accumulator

namespace Crypto.X25519.Ladder

open Crypto.X25519.Add (FieldElement Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Invert.ARM64 (read_store)
open Crypto.Ed25519.Freeze (reduceWords)
open EthLib.Base.ByteOrder (ofLE)

private theorem canonical_branch (before : Arm64.Memory) (dest : BitVec 64) (words : Words)
    {scalar u : FieldElement}
    (correct : ofLE words.bytes = sharedCoordinate scalar u) :
    (if zeroProbe words = 0#64 then (Status.zero, (readWords before dest).bytes)
      else (Status.ok, words.bytes)) = referenceResult scalar u (readWords before dest).bytes := by
  have zero : zeroProbe words = 0#64 ↔ sharedCoordinate scalar u = 0 := by rw [zeroProbe_eq_zero, correct]
  have bytes : words.bytes = EthLib.Base.ByteOrder.toLE 32 (sharedCoordinate scalar u) := by
    rw [← correct, EthLib.Base.ByteOrder.toLE_ofLE]
  rw [referenceResult, ← Pinned.reference_eq_ethLib, reference]
  by_cases empty : zeroProbe words = 0#64
  · rw [if_pos empty, if_pos (zero.mp empty)]
  · have nonempty : sharedCoordinate scalar u ≠ 0 := fun eq => empty (zero.mpr eq)
    rw [if_neg empty, if_neg nonempty, bytes]

private theorem postcondition (memory : Arm64.Memory) (dest : BitVec 64) (words : Words)
    {scalar u : FieldElement}
    (correct : ofLE words.bytes = sharedCoordinate scalar u) :
    let out := if zeroProbe words = 0#64 then memory else storeWords memory dest words
    let code := if zeroProbe words = 0#64 then (7 : BitVec 64) else 0
    (code, (readWords out dest).bytes) =
      let result := referenceResult scalar u (readWords memory dest).bytes
      (BitVec.ofNat 64 result.1.code, result.2) := by
  have branches := canonical_branch memory dest words correct
  have encoded := congrArg (fun result : Status × FieldElement => (BitVec.ofNat 64 result.1.code, result.2)) branches
  by_cases empty : zeroProbe words = 0#64
  · simpa only [if_pos empty, Status.code] using encoded
  · simpa only [if_neg empty, Status.code, read_store] using encoded

theorem ARM64.output_contract (s : Arm64.State) {scalar u : FieldElement}
    (writes : ∀ i : Fin 4, s.mem.canWrite
      (s.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true)
    (correct : ofLE (Crypto.Ed25519.Freeze.ARM64.outputWords s).bytes = sharedCoordinate scalar u) :
    let out := ARM64.finishOutput s
    let destination := s.readReg64 .x20
    let answer := referenceResult scalar u (readWords s.mem destination).bytes
    (out.readReg64 .x0, (readWords out.mem destination).bytes) =
      (BitVec.ofNat 64 answer.1.code, answer.2) := by
  obtain ⟨mem, scalarCode, _, _, _⟩ := ARM64.finishOutput_effect s writes
  dsimp only
  rw [mem, scalarCode]
  exact postcondition _ _ _ correct

theorem X86_64.output_contract (s : X86.Cpu) {scalar u : FieldElement} (live : s.ms = none)
    (target : X86.canonical (s.rip + 40#64) = true)
    (correct : ofLE (Crypto.X25519.Add.X86_64.resultWords s).bytes = sharedCoordinate scalar u) :
    let out := X86_64.finishOutput s
    let destination := s.regs.get .rbp
    let answer := referenceResult scalar u (readWords (Crypto.X86_64.byteView s.mem) destination).bytes
    (out.regs.get .rax, (readWords (Crypto.X86_64.byteView out.mem) destination).bytes) =
      (BitVec.ofNat 64 answer.1.code, answer.2) := by
  obtain ⟨mem, scalarCode, _, _, _⟩ := X86_64.finishOutput_effect s live target
  dsimp only
  rw [mem, scalarCode]
  exact postcondition _ _ _ correct

theorem RISCV64.output_contract (s : Crypto.RISCV64.CPU) {scalar u : FieldElement}
    (correct : ofLE (Crypto.Ed25519.Freeze.RISCV64.outputWords s).bytes = sharedCoordinate scalar u) :
    let out := RISCV64.finishOutput s
    let destination := s.reg 18
    let answer := referenceResult scalar u (readWords s.mem destination).bytes
    (out.reg 10, (readWords out.mem destination).bytes) =
      (BitVec.ofNat 64 answer.1.code, answer.2) := by
  obtain ⟨mem, scalarCode, _, _⟩ := RISCV64.finishOutput_effect s
  dsimp only
  rw [mem, scalarCode]
  exact postcondition _ _ _ correct

end Crypto.X25519.Ladder
