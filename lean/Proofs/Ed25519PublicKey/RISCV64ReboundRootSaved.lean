import Proofs.Ed25519PublicKey.RISCV64ReboundRootFrame
import Proofs.Ed25519PublicKey.RISCV64ReboundLate

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (savedBase caller_enter_saved)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Baseline (BorrowScope)
open Crypto.ARM64.Imported (read8_of_cell)

private theorem bytesToWord (before after : Arm64.Memory) (p : Addr)
    (bytes : ∀ j : Fin 8, after.read8 (p + BitVec.ofNat 64 j.val) =
      before.read8 (p + BitVec.ofNat 64 j.val)) :
    after.read64 p = before.read64 p := by
  unfold Arm64.Memory.read64
  exact congrArg₂ (BitVec.append) (congrArg₂ (BitVec.append) (congrArg₂ (BitVec.append)
    (congrArg₂ (BitVec.append) (congrArg₂ (BitVec.append) (congrArg₂ (BitVec.append)
    (congrArg₂ (BitVec.append) (bytes 7) (bytes 6)) (bytes 5)) (bytes 4)) (bytes 3)) (bytes 2)) (bytes 1)) (bytes 0)

private theorem composeSavedByte (a b c d : Arm64.Memory) (p : Addr)
    (before : b.read8 p = a.read8 p)
    (middle : c.cells p = b.cells p) (after : d.cells p = c.cells p) :
    d.read8 p = a.read8 p :=
  (read8_of_cell p after).trans ((read8_of_cell p middle).trans before)

attribute [local irreducible] reboundEncodeEntry mulReturned encodeReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem reboundRoot_saved {s expanded : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (r : ReboundLateResources s) (l : ReboundPointStage s expanded seed scope)
    (first : FullExpansionResult (publicKeyExpandEntry s) expanded seed)
    (encoder : CallerEncodeResult scope (reboundEncodeEntry (reboundMultiplied expanded)))
    (link : (s.reg 1#5).toNat % 2 = 0) : SavedCallerReturn s (reboundEncoded expanded) := by
  let parent := reboundMultiplied expanded
  let enc := reboundEncodeEntry parent
  let returned := reboundEncoded expanded
  obtain ⟨_, _, _, xEven, yEven, flow⟩ := encoder
  have cpuEven : enc.pc.toNat % 2 = 0 := by
    rw [show enc.pc = _ from l.encoding.pc]
    exact forwardEven _ _ r.entry.pcEven (by decide)
  have powerEven := encodePowerEntry_pcEven enc cpuEven
  refine ⟨link, ?_⟩
  intro i
  let p := savedBase s + wordOffset i.val
  have bytes (j : Fin 8) :
      returned.mem.read8 (p + BitVec.ofNat 64 j.val) = (publicKeySaved s).mem.read8 (p + BitVec.ofNat 64 j.val) := by
    let a := p + BitVec.ofNat 64 j.val
    have one := reboundExpansion_keepsRootByte first i j
    have two := reboundPoint_keepsRootFrame l.view l.run i j
    have three := reboundEncoder_keepsRootSaveCells s parent l.encoding r.geometry flow powerEven xEven yEven i j
    exact composeSavedByte (publicKeySaved s).mem expanded.mem parent.mem returned.mem a one two three
  exact (bytesToWord (publicKeySaved s).mem returned.mem p bytes).trans (caller_enter_saved s 192 i)

end Crypto.Ed25519.PublicKey.RISCV64
