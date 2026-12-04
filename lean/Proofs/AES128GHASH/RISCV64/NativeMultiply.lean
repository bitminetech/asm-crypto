import Proofs.AES128GHASH.RISCV64.NativeCycle
import Proofs.AES128GHASH.RISCV64.ReplayMultiply

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (CodeGrants)

theorem NativeRegisterPath.append {m mid final : Machine} {s middle out : CPU}
    {a b : List GhashOp} {left right : List (List Access)}
    (first : NativeRegisterPath m s a left mid middle)
    (second : NativeRegisterPath mid middle b right final out) :
    NativeRegisterPath m s (a ++ b) (left ++ right) final out := by
  induction first with
  | nil => exact second
  | cons projected retired _ ih => exact .cons projected retired (ih second)

theorem sail_multiply {base : Addr} (s : CPU) (n : Nat) (fits : n ≤ 128)
    (pc : s.pc = base + 0x208#64) (code : loaded base s) (entry : CodeGrants imageBytes base s)
    (place : ChunkCodePlacement imageBytes base s.mem) (reduction : hasReduction s) (initial : rounds s = 128#64)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final obs, NativeRegisterPath m s (multiplyCode n) obs final (runMultiply s n) ∧
      StateAgrees final (runMultiply s n) ∧ SystemRegistersAgree m final := by
  induction n with
  | zero => exact ⟨m, [], .nil _ _, view, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := runMultiply s n
    obtain ⟨after, firstObs, first, afterView, afterSystem⟩ := ih (by omega)
    have progress := multiply_effect s reduction 128 n (by decide) (by omega) initial
    have beforePC : mid.pc = base + 0x208#64 := by
      have midPC := progress.2.2.2.2
      simpa [show ¬ (0 < n ∧ n = 128) by omega, pc] using midPC
    have beforeMem : mid.mem = s.mem := progress.2.2.1
    have keptCode : loaded base mid := by unfold loaded; rw [beforeMem]; exact code
    have stillExecutable : CodeGrants imageBytes base mid :=
      ⟨entry.align, by rw [beforeMem]; exact entry.executable⟩
    have stillPlaced : ChunkCodePlacement imageBytes base mid.mem := by rw [beforeMem]; exact place
    obtain ⟨final, next, finalView, finalSystem⟩ :=
      sail_cycle beforePC keptCode stillExecutable stillPlaced (board.of_system afterSystem) afterView
    exact ⟨final, _, first.append next, finalView, afterSystem.trans finalSystem⟩

theorem sail_multiply_product {base : Addr} (s : CPU) {m : Machine}
    (pc : s.pc = base + 0x208#64) (code : loaded base s) (entry : CodeGrants imageBytes base s)
    (place : ChunkCodePlacement imageBytes base s.mem) (reduction : hasReduction s) (initial : rounds s = 128#64)
    (empty : (limbsState s).sum = ⟨0,0⟩) (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final obs, NativeRegisterPath m s (multiplyCode 128) obs final (runMultiply s 128) ∧
      StateAgrees final (runMultiply s 128) ∧ SystemRegistersAgree m final ∧
      (limbsState (runMultiply s 128)).sum.pack =
        mul (limbsState s).input.pack (limbsState s).factor.pack := by
  obtain ⟨final, obs, run, agreement, stable⟩ :=
    sail_multiply s 128 (by decide) pc code entry place reduction initial board view
  exact ⟨final, obs, run, agreement, stable, multiply_product s reduction initial empty⟩

#print axioms sail_multiply_product
end AES128GHASH.RV64
