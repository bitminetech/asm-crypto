import Proofs.KzgRootsOfUnity.RISCVLoop

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlot epilogue_restores enteredFrame enteredFrame_sp restoredFrame_memory)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)
open Crypto.Kzg.FrInverse.RISCV64 (saved restoreLoads allocation afterFrame restored_frame_matches entered_frame_matches)

private theorem restore_slots (n : Nat) (slots : List (Reg × Nat)) (s : CPU)
    (safe : ∀ slot ∈ slots, slot.1 ≠ 2#5)
    (granted : ∀ slot ∈ slots,
      (Access.read (s.reg 2#5 + BitVec.ofNat 64 (n + 8 * slot.2)) .double).permitted s.mem = true) :
    DataGrants ((restoreLoads n slots).map Op.core ++
      [scalar (.addi 2 2 (BitVec.ofNat 64 (allocation n))) 2, scalar .ret 2]) s := by
  induction slots generalizing s with
  | nil => exact ⟨rfl, rfl, trivial⟩
  | cons slot tail ih =>
    let op := scalar (.load .double slot.1 2 (BitVec.ofNat 64 (n + 8 * slot.2))) 2
    change ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants ((restoreLoads n tail).map Op.core ++
        [scalar (.addi 2 2 (BitVec.ofNat 64 (allocation n))) 2, scalar .ret 2]) (op.step s)
    refine ⟨?_, ih _ (fun p h => safe p (List.mem_cons_of_mem _ h)) ?_⟩
    · change (Access.read (s.reg 2#5 + BitVec.ofNat 64 (n + 8 * slot.2)) .double).permitted s.mem && true = true
      simpa using granted slot List.mem_cons_self
    · intro next hit
      have reg : (op.step s).reg 2#5 = s.reg 2#5 := op.keeps_register s _ (by
        change some slot.1 ≠ some 2#5
        exact fun same => safe slot List.mem_cons_self (Option.some.inj same))
      have mem : (op.step s).mem = s.mem := rfl
      rw [reg, mem]
      exact granted next (List.mem_cons_of_mem _ hit)

private theorem saved_base (s : CPU) : (savedArea s).base = locals s + 64#64 := by
  change s.reg 2#5 - 432#64 + 320#64 = (s.reg 2#5 - 176#64) + 64#64
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem saved_slot (s : CPU) (i : Nat) :
    locals s + BitVec.ofNat 64 (64 + i) = (savedArea s).base + BitVec.ofNat 64 i := by
  rw [saved_base, BitVec.ofNat_add, BitVec.add_assoc]

private theorem epilogue_data {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    (r : LoopEnd base s t order) : DataGrants exit t := by
  obtain ⟨_, _, path⟩ := r.path
  have enclosed : 320 + 104 ≤ (stackArea s).bytes := by change 320 + 104 ≤ 432; decide
  have valid : (savedArea s).Valid := regionSlice_valid _ _ _ c.stack_valid enclosed
  have inStack := regionSlice_inside (stackArea s) 320 104 c.stack_valid enclosed
  have grants (i : Fin 13) :
      (Access.read (t.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i.val)) .double).permitted t.mem = true := by
    rw [r.stack, saved_slot]
    have start : (savedArea s).base.toNat % 8 = 0 := by
      rw [saved_base]
      apply add_aligned_8 _ (by decide)
      have := locals_aligned c
      omega
    have align := add_aligned_8 start (b := BitVec.ofNat 64 (8 * i.val)) (by rw [BitVec.toNat_ofNat]; omega)
    simp only [Crypto.RISCV64.Access.permitted, Crypto.RISCV64.Width.bytes, align, beq_self_eq_true, Bool.true_and]
    apply path.keeps_readable
    exact caller_region_read _ _ valid (fun p h => c.stackRead p (inStack p h)) _ _
      (by change 8 * i.val + 8 ≤ 104; have := i.isLt; omega)
  have bound : ∀ slot ∈ saved.zipIdx, slot.2 < 13 := by decide +kernel
  exact restore_slots _ _ _ (by decide +kernel) (fun slot member => grants ⟨slot.2, bound slot member⟩)

theorem finish_path {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    (r : LoopEnd base s t order) :
    LinkedReplay base t (observations exit t) (runCode exit t) := by
  obtain ⟨_, _, walk⟩ := r.path
  exact fragment_replay fragment_starts.2.2.2.2.2.2.2.2.2.2
    r.pc (walk.keeps_code c.code) (walk.keep_fetch c.root_fetch) (epilogue_data c r)

def stepBound (order : Nat) := initialBound + 1000 * (order - 1) + 20

structure Returned (base : Addr) (s t : CPU) (order : Nat) : Prop where
  path : ∃ events : List (List Access), events.length ≤ stepBound order ∧ LinkedReplay base s events t
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  written : Prefix t.mem (s.reg 10#5) order order

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1900000 in
theorem finish {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    (r : LoopEnd base s t order) : ∃ out, Returned base s out order := by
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
  rw [effect] at tail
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
  refine ⟨_, ⟨_, ?_, walk.append tail⟩, ?_, ?_, ?_, ?_⟩
  · simp only [stepBound, List.length_append, observations_length]
    have exitBound : exit.length ≤ 19 := by decide +kernel
    omega
  · rw [place]; exact abi.2.1
  · rw [place]; exact abi.1
  · rw [place]; exact abi.2.2
  · rw [noWrite]; exact r.written

end Crypto.Kzg.RootsOfUnity.RISCV64
