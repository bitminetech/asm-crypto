import Reference.SHA512Digest
import Proofs.SHA512OneShot.ARM64BlockLoopControl

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.Reference.SHA512Digest (stateWords_injective)
open Crypto.SHA512Block.ARM64
open Crypto.SHA512Block.RISCV64 (wordOffset)

def runBlock (s : Arm64.State) : Arm64.State :=
  runDecoded blockLatch (compressorDigest (runDecoded blockSetup s))

def runBlocks : Nat → Arm64.State → Arm64.State
  | 0, s => s
  | n + 1, s => runBlocks n (runBlock s)

structure BlockOperand (s : Arm64.State) (block : Block) : Prop where
  compressor : CompressionInput (runDecoded blockSetup s)
  bytes : initialBlock (runDecoded blockSetup s) = block

def LoopInputs : List Block → Arm64.State → Prop
  | [], _ => True
  | block :: rest, s => BlockOperand s block ∧ LoopInputs rest (runBlock s)

private theorem prepared_count (s : Arm64.State) :
    (runDecoded blockSetup s).readReg64 .x2 = s.readReg64 .x2 := by
  rw [blockSetup_effect]
  rfl

private theorem prepared_hash (s : Arm64.State) :
    hashAddress (runDecoded blockSetup s) = hashAddress s := by
  rw [blockSetup_effect]
  rfl

private theorem prepared_memory (s : Arm64.State) :
    (runDecoded blockSetup s).mem = s.mem := by
  rw [blockSetup_effect]
  rfl

private theorem hashWord (s : Arm64.State) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.read64 (hashAddress s + wordOffset i.val) := by
  fin_cases i <;> rfl

set_option maxRecDepth 8192 in
theorem runBlock_hash (s : Arm64.State) (block : Block) (ready : BlockOperand s block) (remaining : BitVec 64)
    (count : s.readReg64 .x2 = remaining + 1#64) :
    inputHash (runBlock s) = compress block (inputHash s) ∧
      (runBlock s).readReg64 .x2 = remaining := by
  let setup := runDecoded blockSetup s
  have progress := compressorDigest_control setup ready.compressor
  have poised := blockLatch_effect (compressorDigest setup) remaining
    (progress.blocks.trans ((prepared_count s).trans count))
  have before : inputHash setup = inputHash s := by
    simp only [setup, inputHash, digestWord, prepared_hash, prepared_memory]
  refine ⟨?_, poised.count⟩
  apply stateWords_injective
  apply Vector.ext
  intro i inside
  change (inputHash (runBlock s)).words.get ⟨i, inside⟩ = (compress block (inputHash s)).words.get ⟨i, inside⟩
  rw [hashWord, show (runBlock s).mem = (compressorDigest setup).mem from poised.memory,
    show hashAddress (runBlock s) = hashAddress (compressorDigest setup) from poised.hash, progress.context,
    compressorDigest_reference setup ready.compressor ⟨i, inside⟩, ready.bytes, before]

set_option maxRecDepth 8192 in
theorem runBlocks_hash (blocks : List Block) (s : Arm64.State) (ready : LoopInputs blocks s)
    (count : s.readReg64 .x2 = BitVec.ofNat 64 blocks.length) :
    inputHash (runBlocks blocks.length s) =
      blocks.foldl (fun digest block => compress block digest) (inputHash s) := by
  induction blocks generalizing s with
  | nil => rfl
  | cons block rest ih =>
    obtain ⟨first, tail⟩ := ready
    have counter : s.readReg64 .x2 = BitVec.ofNat 64 rest.length + 1#64 := by
      simpa only [List.length_cons, BitVec.ofNat_add] using count
    have step := runBlock_hash s block first (BitVec.ofNat 64 rest.length) counter
    change inputHash (runBlocks rest.length (runBlock s)) = _
    simp only [List.foldl_cons, ih _ tail step.2, step.1]

end Crypto.SHA512OneShot.ARM64
