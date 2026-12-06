import Proofs.Ed25519PublicKey.RISCV64PointSelectLoop
import Proofs.Ed25519PublicKey.SailEd25519PointSelectWordDecode
import Proofs.SHA512Block.RISCV64BlockCoreSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64 (FrozenRun SegmentAccess frozen_append segment_sail)

private theorem selectWord_checked :
    checkFragment pointSelectImage 0 pointSelectWord = true ∧
      (pointSelectImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

private theorem selectWord_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < pointSelectImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk pointSelectImage m n := by
  apply ed25519pointselectwordDecodeAtStarts m profile
  have indexes : List.range pointSelectImage.length = checkedEd25519PointSelectWordStarts :=
    Option.some.inj ed25519pointselectwordDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

structure PointSelectPlacement (s : CPU) where
  iterate : ∀ i : Fin 16, SegmentAccess pointSelectImage pointSelectWord (selectLoop s i.val)
    (selectLoop s (i.val + 1))

private theorem selectIterations_sail (s : CPU) (n : Nat) (fit : n ≤ 16)
    (place : PointSelectPlacement s) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events out, FrozenRun 0 m s events out (selectLoop s n) ∧ StateAgrees out (selectLoop s n) ∧
      SystemRegistersAgree m out := by
  induction n with
  | zero => exact ⟨[], m, .nil _ _ _, view, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨front, before, ran, agrees, system⟩ := ih (by omega)
    obtain ⟨last, out, step, done, next⟩ :=
      segment_sail (place.iterate ⟨n, by omega⟩) selectWord_checked.1 selectWord_checked.2
        selectWord_decode (board.of_system system) agrees
    exact ⟨front ++ last, out, frozen_append ran step, done, system.trans next⟩

theorem selectLoop_sail (s : CPU) (bit : Bool) (mask : s.reg 6#5 = if bit then -1#64 else 0#64)
    (limit : s.reg 28#5 = s.reg 7#5 + 128#64) (valid : (s.reg 7#5).toNat + 128 < 2^64)
    (place : PointSelectPlacement s) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events out, FrozenRun 0 m s events out (selectLoop s 16) ∧ StateAgrees out (selectLoop s 16) ∧
      SystemRegistersAgree m out ∧ PointSelectLoopView s (selectLoop s 16) 16 bit := by
  obtain ⟨events, out, ran, agrees, system⟩ := selectIterations_sail s 16 (by decide) place board view
  exact ⟨events, out, ran, agrees, system, selectLoop_effect s bit mask limit valid 16 (by decide)⟩

end Crypto.Ed25519.PublicKey.RISCV64
