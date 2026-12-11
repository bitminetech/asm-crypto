import Proofs.SHA512Blocks.ARM64LoopAdmission
import Proofs.SHA512Blocks.MemoryWriteEncoding

namespace Crypto.SHA512Blocks.ARM64

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay localInstruction)
open Crypto.SHA512Block.ARM64 (blockProgram inputHash hashAddress)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.Reference.SHA512Blocks (readState writeState sha512Blocks)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ChaCha20 (readBytes)

def snapshot (s : Arm64.State) (count : Word) : Arguments :=
  ⟨count, readBytes s.mem (addresses s).data (128 * count.toNat), readBytes s.mem (addresses s).hash 64⟩

private theorem capturedByte (m : Arm64.Memory) (p : Word) (size : Nat) (i : Fin size) :
    (readBytes m p size)[i.val].toBitVec = m.read8 (p + BitVec.ofNat 64 i.val) := by
  simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

structure Subcall (s : Arm64.State) (count : Word) : Prop where
  geometry : EntryRanges (addresses s) count (frame s) (code s) (constants s) (link s)
  memory : BlockMemory s (snapshot s count) s.mem
  countRead : s.mem.canRead (s.readReg64 .x2) 8 = true
  countValue : ARM64.countValue s = count
  text : (blockProgram s.pc).CodeLoaded s.mem
  alive : s.status = .Running

theorem Subcall.blocks {s : Arm64.State} {count : Word} (m : Subcall s count) :
    Crypto.SHA512OneShot.ARM64.LoopInputs (argumentBlocks (snapshot s count)) (prepared s) :=
  loopInputs_fromRanges s (snapshot s count) m.geometry m.memory m.text m.countRead m.countValue m.alive

theorem Subcall.countLength {s : Arm64.State} {count : Word} (m : Subcall s count) :
    ARM64.countValue s = BitVec.ofNat 64 (argumentBlocks (snapshot s count)).length := by
  rw [m.countValue, length_args]
  change count = BitVec.ofNat 64 count.toNat
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Subcall.result {s : Arm64.State} {count : Word} (m : Subcall s count) :
    CompressionResult s (returned s count.toNat) (argumentBlocks (snapshot s count)) := by
  have result := returned_result s (argumentBlocks (snapshot s count)) m.countRead m.countLength m.blocks
  rw [length_args] at result
  exact result

set_option maxRecDepth 8192 in
theorem Subcall.publicTrace {s t : Arm64.State} {count : Word}
    (m : Subcall s count) (n : Subcall t count) (same : PubliclyAgrees s t) :
    ∃ (codeList : List Arm64.Instr) (trace : List InstructionObservation),
      Replay (blockProgram s.pc) s codeList trace (returned s count.toNat) ∧
      Replay (blockProgram s.pc) t codeList trace (returned t count.toNat) ∧
      codeList.all localInstruction = true ∧ trace.length ≤ 16000 * count.toNat + 6 := by
  have sizes : (argumentBlocks (snapshot s count)).length = (argumentBlocks (snapshot t count)).length := by
    rw [length_args, length_args]
    rfl
  have fits : (argumentBlocks (snapshot s count)).length < 2 ^ 64 := by
    rw [length_args]
    exact count.isLt
  have text : (blockProgram s.pc).CodeLoaded t.mem := same.body.pc.symm ▸ n.text
  obtain ⟨ops, events, first, second, forms, bound, _⟩ := returned_tracePublic _ _ sizes fits m.blocks n.blocks
    rfl same.body.pc.symm m.countRead n.countRead m.text text m.alive n.alive same m.countLength n.countLength
  rw [length_args] at first second bound
  exact ⟨ops, events, first, second, forms, bound⟩

theorem snapshot_data (s : Arm64.State) (count : Word) (i : Fin (128 * count.toNat)) :
    (snapshot s count).data[i.val].toBitVec =
      s.mem.read8 ((addresses s).data + BitVec.ofNat 64 i.val) :=
  capturedByte _ _ _ i

theorem snapshot_state (s : Arm64.State) (count : Word) (i : Fin 64) :
    (snapshot s count).state[i.val].toBitVec =
      s.mem.read8 ((addresses s).hash + BitVec.ofNat 64 i.val) :=
  capturedByte _ _ _ i

end Crypto.SHA512Blocks.ARM64
