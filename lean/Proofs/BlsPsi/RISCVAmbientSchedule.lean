import Proofs.BlsPsi.RISCVAmbient

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (Replay SailRun CheckedSailImage)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.BlsG2Affine.RISCV64 (SailPath)
open Crypto.BlsFp6Mul.RISCV64 (restore_replay)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

theorem MultiplyPath.retire_original {base : Addr} {c : Caller base} {s t serial current : CPU} {events}
    (run : MultiplyPath (clip c) s events t) (env : c.Environment) (tick : Nat)
    (seen : s = view (scope base c.cpu) serial)
    (agree : BorrowAgreement (scope base c.cpu).protected serial current)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m current) :
    ∃ final out physical, MultiplySailPath env.schedule tick m current events final out ∧
      Retirement c serial t events m physical out final := by
  induction run generalizing tick m serial current with
  | nil =>
    exact ⟨m, current, serial, .nil _ _ _,
      ⟨.nil _, seen, fun _ _ => rfl, state, fun _ _ => rfl, agree⟩⟩
  | @segment s next t first rest i ctx path _ back =>
    obtain ⟨mid, out, raw, walked, left⟩ :=
      segment_actual (.multiply i) path i.verified ctx env tick seen agree board state
    obtain ⟨final, result, physical, tail, right⟩ :=
      back (tick+first.length) left.clipped left.related (board.of_system left.stable) left.agrees
    exact ⟨final, result, physical, .segment walked tail, left.append right⟩

theorem Native.retire_original {base : Addr} {c : Caller base} {s t serial current : CPU} {events}
    (run : Native (clip c) s events t) (env : c.Environment) (tick : Nat)
    (seen : s = view (scope base c.cpu) serial)
    (agree : BorrowAgreement (scope base c.cpu).protected serial current)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m current) :
    ∃ final out physical, SailPath env.schedule (affineInverseBase base c.cpu) tick m current events final out ∧
      Retirement c serial t events m physical out final := by
  induction run generalizing tick m serial current with
  | wrapper ctx path =>
    obtain ⟨final, out, physical, walked, evidence⟩ :=
      segment_actual .wrapper path wrapper_sail ctx env tick seen agree board state
    exact ⟨final, out, physical, .wrapper walked, evidence⟩
  | negate ctx path =>
    obtain ⟨final, out, physical, walked, evidence⟩ :=
      segment_actual .negate path Neg.sail_image ctx env tick seen agree board state
    exact ⟨final, out, physical, .negate walked, evidence⟩
  | multiply path =>
    obtain ⟨final, out, physical, walked, evidence⟩ :=
      path.retire_original env tick seen agree board state
    exact ⟨final, out, physical, .multiply walked, evidence⟩
  | affine path =>
    obtain ⟨physical, final, out, raw, clipped, frame, sail, agrees, stable, related⟩ :=
      Crypto.BlsG2Affine.RISCV64.Ambient.scheduled_full path env.schedule tick env.ram seen agree board state
    have address : Crypto.BlsG2Affine.RISCV64.inverseBase (affineCall (clip c)).cpu =
        affineInverseBase base c.cpu :=
      affine_base_agrees (affine_entry (clip c))
    rw [address] at sail
    exact ⟨final, out, physical, .affine sail, ⟨.affine (affine_entry (clip c)).pc raw, clipped, frame, agrees, stable, related⟩⟩
  | @append s t u first rest _ _ front back =>
    obtain ⟨mid, out, physical, f, left⟩ := front tick seen agree board state
    obtain ⟨final, result, endState, g, right⟩ :=
      back (tick+first.length) left.clipped left.related (board.of_system left.stable) left.agrees
    exact ⟨final, result, endState, .append f g, left.append right⟩

end Crypto.BlsPsi.RISCV64
