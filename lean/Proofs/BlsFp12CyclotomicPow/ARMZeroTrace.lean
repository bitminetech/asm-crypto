import Proofs.BlsFp12CyclotomicPow.ARMZero
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Conjugate.ARM64 (pairTarget)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canWrite)

def writeZeroEvent (pc sp dst : Word) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, [⟨true, dst, 8⟩, ⟨true, dst + 8#64, 8⟩]⟩

def writeZeroEvents (n : Nat) (pc sp dst : Word) : List InstructionObservation :=
  (List.range n).map fun i =>
    writeZeroEvent (pc + BitVec.ofNat 64 (4 * i)) sp (dst + BitVec.ofNat 64 (16 * i))

private theorem zero_pair_trace (s : Arm64.State)
    (low : s.mem.canWrite (pairTarget s) 8 = true)
    (high : s.mem.canWrite (pairTarget s + 8#64) 8 = true) :
    instructionObservation zeroPair s = writeZeroEvent s.pc s.sp (pairTarget s) := by
  have step := zero_pair s low high
  unfold instructionObservation writeZeroEvent
  change (⟨s.pc, (runDecoded [zeroPair] s).pc, s.sp, (runDecoded [zeroPair] s).sp,
      [⟨true, pairTarget s, 8⟩, ⟨true, pairTarget s + 8#64, 8⟩]⟩ : InstructionObservation) = _
  rw [step.2.2.1, step.2.2.2.2]

theorem zero_prefix_trace (s : Arm64.State) (n : Nat)
    (writable : ∀ i : Fin (2 * n), s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (List.replicate n zeroPair) s = writeZeroEvents n s.pc s.sp (pairTarget s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have oldGrant (i : Fin (2*n)) :
        s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8*i.val)) 8 = true :=
      writable ⟨i.val, by have := i.isLt; omega⟩
    let mid := runDecoded (List.replicate n zeroPair) s
    have old := zero_prefix s n oldGrant
    have wl : mid.mem.canWrite (pairTarget mid) 8 = true := by
      rw [old.memory, old.target, ← show 8 * (2*n) = 16*n by omega, writeWords_canWrite]
      exact writable ⟨2*n, by omega⟩
    have wh : mid.mem.canWrite (pairTarget mid + 8#64) 8 = true := by
      rw [old.memory, old.target, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← show 8 * (2*n+1) = 16*n+8 by omega, writeWords_canWrite]
      exact writable ⟨2*n+1, by omega⟩
    rw [List.replicate_succ', decodedEvents_append, ih oldGrant]
    change _ ++ [instructionObservation zeroPair mid] = _
    rw [zero_pair_trace mid wl wh, old.pc, old.stack, old.target]
    simp only [writeZeroEvents, List.range_succ, List.map_append, List.map_cons, List.map_nil]

end Crypto.BlsFp12CyclotomicPow.ARM64
