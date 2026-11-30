import Proofs.ChaCha20.ARM64StreamResult

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside)

private theorem stream_args (s : Arm64.State) :
    let start := streamSetup s
    streamKey start = s.readReg64 .x0 ∧ streamNonce start = s.readReg64 .x1 ∧
    streamCounter start = UInt32.ofBitVec (s.readReg32 .x2) ∧
    sourceBase start = s.readReg64 .x3 ∧ targetBase start = s.readReg64 .x4 ∧
    remainingBytes start = (s.readReg64 .x5).toNat := by
  simp (config := { decide := true }) [streamSetup, installXorArgs, enteredState,
    streamKey, streamNonce, streamCounter, remainingBytes, sourceBase, targetBase,
    Arm64.State.readReg32, Arm64.State.writeReg32, BitVec.truncate_eq_setWidth, Arm64.Reg.x0,
    Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x19,
    Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x29]
  all_goals first | rfl | (cases s; rfl)

def inputDisjoint (s : Arm64.State) (p : Address) (n : Nat) : Prop :=
  ∀ i < n, 96 ≤ (atByte p i - wrapperFrame s).toNat

private theorem inputs_preserved (s : Arm64.State) (p : Address) (n : Nat) (apart : inputDisjoint s p n) :
    readBytes (streamSetup s).mem p n = readBytes s.mem p n := by
  apply Vector.ext
  intro i hi
  have stable : (streamSetup s).mem.cells (atByte p i) = s.mem.cells (atByte p i) :=
    writeWords_outside _ _ _ _ _ (apart i hi)
  simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, atByte] at stable ⊢
  rw [stable]

/-- The stream result uses the original caller bytes, independently of the
entry contents of its output and stack. The stack spill cannot alias inputs. -/
theorem xor_reference (s : Arm64.State) (entry : XorEntry s)
    (keyAway : inputDisjoint s (s.readReg64 .x0) 32)
    (nonceAway : inputDisjoint s (s.readReg64 .x1) 12)
    (sourceAway : inputDisjoint s (s.readReg64 .x3) (s.readReg64 .x5).toNat) :
    Crypto.Reference.chacha20Xor (readBytes s.mem (s.readReg64 .x0) 32)
      (UInt32.ofBitVec (s.readReg32 .x2)) (readBytes s.mem (s.readReg64 .x1) 12)
      (memoryBuffer s.mem (s.readReg64 .x3) (s.readReg64 .x5).toNat) =
      .ok (memoryBuffer (runXor s).mem (s.readReg64 .x4) (s.readReg64 .x5).toNat) := by
  obtain ⟨k, n, c, src, dst, sz⟩ := stream_args s
  have out := (xor_serial s entry).reference
  change Crypto.Reference.chacha20Xor (readBytes (streamSetup s).mem (streamKey (streamSetup s)) 32)
    (streamCounter (streamSetup s)) (readBytes (streamSetup s).mem (streamNonce (streamSetup s)) 12)
    (memoryBuffer (streamSetup s).mem (sourceBase (streamSetup s)) (remainingBytes (streamSetup s))) = _ at out
  rw [k, n, c, src, dst, sz, inputs_preserved _ _ _ keyAway, inputs_preserved _ _ _ nonceAway] at out
  have read : memoryBuffer (streamSetup s).mem (s.readReg64 .x3) (s.readReg64 .x5).toNat =
      memoryBuffer s.mem (s.readReg64 .x3) (s.readReg64 .x5).toNat := by
    simp only [memoryBuffer, inputs_preserved _ _ _ sourceAway]
  rw [read] at out
  exact out

end Crypto.ChaCha20.ARM64
