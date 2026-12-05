import Proofs.KzgRootsOfUnity.RISCVPaired

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256 (regionSlice_valid stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (epilogue_restores enteredFrame enteredFrame_sp restoredFrame_memory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.FrInverse.RISCV64 (afterFrame restored_frame_matches entered_frame_matches)

private theorem saved_base (s : CPU) : (savedArea s).base = locals s + 64#64 := by
  change s.reg 2#5 - 432#64 + 320#64 = (s.reg 2#5 - 176#64) + 64#64
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem saved_slot (s : CPU) (i : Nat) :
    locals s + BitVec.ofNat 64 (64 + i) = (savedArea s).base + BitVec.ofNat 64 i := by
  rw [saved_base, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1900000 in
theorem finished_result {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    (r : LoopEnd base s t order) : Returned base s (runCode exit t) order := by
  obtain ⟨_, loopBound, walk⟩ := r.path
  have tail := finish_path c r
  have effect : runCode exit t = afterFrame 64 t := by
    unfold exit
    have map (xs : List Crypto.X25519.Invert.RISCV64.Op) (u : CPU) :
        runCode (xs.map Op.core) u = Crypto.Kzg.FrInverse.RISCV64.run xs u := by
      induction xs generalizing u with
      | nil => rfl
      | cons op next ih => exact ih (op.step u)
    rw [map, Crypto.Kzg.FrInverse.RISCV64.frame_exit]
  rw [effect] at tail ⊢
  have stack : t.reg 2#5 = (enteredFrame .entry s).reg 2#5 := by
    rw [enteredFrame_sp]
    exact r.stack
  have cells (i : Fin 104) :
      t.mem.cells (t.reg 2#5 + BitVec.ofNat 64 (64 + i.val)) =
        (enteredFrame .entry s).mem.cells (t.reg 2#5 + BitVec.ofNat 64 (64 + i.val)) := by
    rw [← (entered_frame_matches s).2, r.stack, saved_slot]
    apply r.saves
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.stack_valid (by change 320 + 104 ≤ 432; decide))
      _ i.isLt
  have abi := epilogue_restores .entry s t stack c.returnAlign cells
  have place := (restored_frame_matches t).2
  have noWrite : (afterFrame 64 t).mem = t.mem := by rw [place, restoredFrame_memory]
  refine ⟨⟨_, ?_, walk.append tail⟩, ?_, ?_, ?_, ?_⟩
  · simp only [stepBound, List.length_append, observations_length]
    have exitBound : exit.length ≤ 19 := by decide +kernel
    omega
  · rw [place]; exact abi.2.1
  · rw [place]; exact abi.1
  · rw [place]; exact abi.2.2
  · rw [noWrite]; exact r.written

theorem paired_with_results {base : Addr} {s t : CPU} {order : Nat}
    (a : Invocation base s order) (b : Invocation base t order)
    (stack : s.reg 2#5 = t.reg 2#5) (table : s.reg 10#5 = t.reg 10#5) :
    ∃ u v events, LinkedReplay base s events u ∧ LinkedReplay base t events v ∧
      Returned base s u order ∧ Returned base t v order := by
  obtain ⟨k, lo, hi, rfl⟩ := a.validOrder
  have two : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have fits : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  obtain ⟨ga, setupA⟩ := setup a lo hi
  obtain ⟨gb, setupB⟩ := setup b lo hi
  obtain ⟨_, prefixA, prefixB⟩ := setup_paired a b setupA setupB stack
  obtain ⟨ra, answerA, powerA⟩ := root_value_segment a setupA
  obtain ⟨rb, answerB, powerB⟩ := root_value_segment b setupB
  obtain ⟨_, rootA, rootB⟩ := power_paired powerA powerB stack
  obtain ⟨ia, firstA, beginA⟩ := first_value_segment a answerA two
  obtain ⟨ib, firstB, beginB⟩ := first_value_segment b answerB two
  rw [← table] at beginB
  obtain ⟨u, v, _, pathA, pathB, endA, endB⟩ :=
    paired_loop a b firstA.loop_start firstB.loop_start stack table (by decide) (by omega) fits
  have tailA := finish_path a endA
  have tailB := finish_path b endB
  rw [← finish_events_public (endA.pc.trans endB.pc.symm)
    (endA.stack.trans ((congrArg (· - 176#64) stack).trans endB.stack.symm))] at tailB
  exact ⟨_, _, _, (((prefixA.append rootA).append beginA).append pathA).append tailA,
    (((prefixB.append rootB).append beginB).append pathB).append tailB,
    finished_result a endA, finished_result b endB⟩

end Crypto.Kzg.RootsOfUnity.RISCV64
