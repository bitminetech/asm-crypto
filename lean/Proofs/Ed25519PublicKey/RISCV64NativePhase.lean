import Proofs.Ed25519PublicKey.RISCV64NativePath
import Proofs.SHA512Block.RISCV64SeedSailPhases

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64 (SeedPhase)

def NativePhase (s t : CPU) : Prop :=
  ∀ (m : Machine), ScalarBoard m → StateAgrees m s →
    ∃ events next, NativePath 0 m s events next t ∧ StateAgrees next t ∧ SystemRegistersAgree m next

theorem NativePhase.seed {s t : CPU} (phase : SeedPhase s t) : NativePhase s t := by
  intro m board view
  obtain ⟨events, out, path, ready, state⟩ := phase m board view
  exact ⟨events, out, seed_toNativePath path, ready, state⟩

theorem NativePhase.trans {s m t : CPU} (front : NativePhase s m) (back : NativePhase m t) :
    NativePhase s t := by
  intro initial board view
  obtain ⟨one, mid, left, agrees, delta⟩ := front initial board view
  obtain ⟨two, output, right, final, system⟩ := back mid (board.of_system delta) agrees
  exact ⟨one ++ two, output, left.append right, final, delta.trans system⟩

end Crypto.Ed25519.PublicKey.RISCV64
