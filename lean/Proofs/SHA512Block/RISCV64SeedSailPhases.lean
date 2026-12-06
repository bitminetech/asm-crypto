import Proofs.SHA512Block.RISCV64BlockCoreSail
import Proofs.SHA512Block.RISCV64SeedSailProjection

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op execute checkFragment decodeChunk)

def SeedPhase (s t : CPU) : Prop :=
  ∀ (m : Machine), ScalarBoard m → StateAgrees m s →
    ∃ events next, SeedRun 0 m s events next t ∧ StateAgrees next t ∧ SystemRegistersAgree m next

theorem SeedPhase.refl (s : CPU) : SeedPhase s s :=
  fun m _ view => ⟨[], m, .nil _ _ _, view, fun _ _ => rfl⟩

theorem SeedPhase.trans {s t out : CPU}
    (first : SeedPhase s t) (last : SeedPhase t out) : SeedPhase s out := by
  intro m board view
  obtain ⟨front, before, ran, agrees, prev⟩ := first m board view
  obtain ⟨back, final, finished, next, sys⟩ := last before (board.of_system prev) agrees
  exact ⟨front ++ back, final, ran.append finished, next, prev.trans sys⟩

theorem SeedPhase.loop (n : Nat) (states : Nat → CPU)
    (steps : ∀ i : Fin n, SeedPhase (states i.val) (states (i.val + 1))) :
    SeedPhase (states 0) (states n) := by
  induction n with
  | zero => exact SeedPhase.refl _
  | succ n ih =>
    apply (ih (fun i => steps i.castSucc)).trans
    exact steps ⟨n, by omega⟩

theorem SeedPhase.segment {image : List (Array UInt8)} {code : List Op} {s : CPU}
    (place : SegmentAccess image code s (execute code s))
    (checked : checkFragment image 0 code = true)
    (valid : (image.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < image.length →
      ChunkImageDecodeAt polyInstruction decodeChunk image m n) :
    SeedPhase s (execute code s) := by
  intro m board view
  obtain ⟨events, out, ran, agrees, sys⟩ := segment_sail place checked valid decode board view
  exact ⟨events, out, ran.toSeedRun, agrees, sys⟩

end Crypto.SHA512Block.RISCV64
