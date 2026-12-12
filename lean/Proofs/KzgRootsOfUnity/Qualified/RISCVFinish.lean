import Proofs.KzgRootsOfUnity.Qualified.RISCVStart

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)
open Crypto.Kzg.FrPow.RISCV64 (saved restoreLoads allocation afterFrame framed epilogue stackBase powerFrame powerSaved power_saved_base saved_words saveValue restoredWords loadWord)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.RISCV64 (reg_put)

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

private theorem saved_base (s : CPU) : (savedArea s).base = locals s + 80#64 := by
  change s.reg 2#5 - 480#64 + 368#64 = (s.reg 2#5 - 192#64) + 80#64
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem saved_slot (s : CPU) (i : Nat) :
    locals s + BitVec.ofNat 64 (80 + i) = (savedArea s).base + BitVec.ofNat 64 i := by
  rw [saved_base, BitVec.ofNat_add, BitVec.add_assoc]

def cleared (s : CPU) : CPU := (s.put 10#5 0).advance 2

private theorem clear_stack (s : CPU) : (cleared s).reg 2#5 = s.reg 2#5 := by
  unfold cleared
  rw [Crypto.RISCV64.reg_advance, reg_put, if_neg (by decide : (2#5 : Reg) ≠ 10#5), if_neg (by decide : (2#5 : Reg) ≠ 0)]

private theorem epilogue_data {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    (r : LoopEnd base s t order) : DataGrants exit t := by
  obtain ⟨_, _, path⟩ := r.path
  have enclosed : 368 + 104 ≤ (stackArea s).bytes := by change 368 + 104 ≤ 480; decide
  have valid : (savedArea s).Valid := regionSlice_valid _ _ _ c.stack_valid enclosed
  have inStack := regionSlice_inside (stackArea s) 368 104 c.stack_valid enclosed
  have grants (i : Fin 13) :
      (Access.read (t.reg 2#5 + BitVec.ofNat 64 (80 + 8 * i.val)) .double).permitted t.mem = true := by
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
  have step : (scalar (.addi 10 0 0) 2).step t = cleared t := by
    change Crypto.Kzg.FrPow.RISCV64.statusZero.step t = _
    exact Crypto.Kzg.FrPow.RISCV64.status_effect t
  refine ⟨rfl, ?_⟩
  rw [step]
  simp only [List.nil_append, epilogue, List.map_append, List.map_cons, List.map_nil]
  apply restore_slots _ _ _ (by decide +kernel)
  intro slot member
  rw [clear_stack, show (cleared t).mem = t.mem from rfl]
  exact grants ⟨slot.2, bound slot member⟩

theorem finish_path {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    (r : LoopEnd base s t order) :
    LinkedReplay base t (observations exit t) (runCode exit t) := by
  obtain ⟨_, _, walk⟩ := r.path
  have checked : checkFragment .roots 0xd4 exit = true := by decide +kernel
  exact fragment_replay checked
    r.pc (walk.keeps_code c.code) (walk.keep_fetch c.root_fetch) (epilogue_data c r)


theorem exit_effect (s : CPU) : runCode exit s = afterFrame 80 (cleared s) := by
  have cons (op : Op) (tail : List Op) (s : CPU) :
      runCode (op :: tail) s = runCode tail (op.step s) := rfl
  rw [exit, List.singleton_append, cons]
  have same : (scalar (.addi 10 0 0) 2).step s = cleared s := by
    change Crypto.Kzg.FrPow.RISCV64.statusZero.step s = _
    exact Crypto.Kzg.FrPow.RISCV64.status_effect s
  rw [same]
  have map (xs : List Crypto.X25519.Invert.RISCV64.Op) (u : CPU) :
      runCode (xs.map Op.core) u = Crypto.Kzg.FrPow.RISCV64.run xs u := by
    induction xs generalizing u with
    | nil => rfl
    | cons op next ih => exact ih (op.step u)
  rw [map, Crypto.Kzg.FrPow.RISCV64.frame_exit]

private theorem framed_memory (s : CPU) : (framed 80 s).mem = (powerFrame s).mem := by
  let savedMemory := Crypto.Kzg.FrPow.RISCV64.savedMemory
  change savedMemory 80 (s.put 2#5 (stackBase 80 s)) saved.zipIdx =
    savedMemory 96 (s.put 2#5 (stackBase 96 s)) saved.zipIdx
  simp only [savedMemory, Crypto.Kzg.FrPow.RISCV64.savedMemory]
  have sp (n : Nat) : (s.put 2#5 (stackBase n s)).reg 2#5 = stackBase n s := by rw [reg_put]; rfl
  simp only [sp]
  have agree (slots : List (Reg × Nat)) (m : Arm64.Memory)
      (safe : ∀ item ∈ slots, item.1 ≠ 2#5) :
      slots.foldl (fun mem (r, i) => mem.write64 (stackBase 80 s + BitVec.ofNat 64 (80 + 8 * i))
        ((s.put 2#5 (stackBase 80 s)).reg r)) m =
      slots.foldl (fun mem (r, i) => mem.write64 (stackBase 96 s + BitVec.ofNat 64 (96 + 8 * i))
        ((s.put 2#5 (stackBase 96 s)).reg r)) m := by
    induction slots generalizing m with
    | nil => rfl
    | cons next tail ih =>
      obtain ⟨r, i⟩ := next
      simp only [List.foldl_cons]
      have addr : stackBase 80 s + BitVec.ofNat 64 (80 + 8 * i) =
          stackBase 96 s + BitVec.ofNat 64 (96 + 8 * i) := by
        rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
        have left : stackBase 80 s + 80#64 = s.reg 2#5 - 112#64 := by
          change s.reg 2#5 - (112#64 + 80#64) + 80#64 = _
          rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
        have right : stackBase 96 s + 96#64 = s.reg 2#5 - 112#64 := by
          change s.reg 2#5 - (112#64 + 96#64) + 96#64 = _
          rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
        rw [show BitVec.ofNat 64 80 = 80#64 from rfl, show BitVec.ofNat 64 96 = 96#64 from rfl, left, right]
      have ne := safe (r, i) List.mem_cons_self
      have reg : (s.put 2#5 (stackBase 80 s)).reg r = (s.put 2#5 (stackBase 96 s)).reg r := by
        rw [reg_put, reg_put, if_neg ne, if_neg ne]
      rw [addr, reg]
      exact ih _ (fun item h => safe item (List.mem_cons_of_mem _ h))
  exact agree _ _ (by decide +kernel)

private theorem saved_word {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    (r : LoopEnd base s t order) (i : Fin 13) :
    (cleared t).mem.read64 ((cleared t).reg 2#5 + BitVec.ofNat 64 (80 + 8 * i.val)) = saveValue s i.val := by
  have sp : (cleared t).reg 2#5 = locals s := by
    unfold cleared
    rw [Crypto.RISCV64.reg_advance, reg_put, if_neg (by decide : (2#5 : Reg) ≠ 10#5), if_neg (by decide : (2#5 : Reg) ≠ 0)]
    exact r.stack
  change t.mem.read64 ((cleared t).reg 2#5 + BitVec.ofNat 64 (80 + 8 * i.val)) = _
  rw [sp, saved_slot]
  have same : t.mem.read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) =
      (framed 80 s).mem.read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply r.saves
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.stack_valid (by change 368 + 104 ≤ 480; decide)) _
      (by change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega)
  have place : (savedArea s).base = (powerSaved s).base := by
    rw [power_saved_base]
    unfold savedArea stackArea
    rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  rw [same, framed_memory, place, saved_words]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

private theorem restore_reg (s : CPU) (i : Fin 13) :
    (afterFrame 80 s).reg (saved[i.val]?.getD 0) =
      s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (80 + 8 * i.val)) := by
  fin_cases i <;>
    simp (config := {decide := true}) [afterFrame, restoredWords, saved, loadWord, CPU.reg, CPU.put]

def stepBound (order : Nat) : Nat := initialBound + 1000 * (order - 1) + 20

structure Returned (base : Addr) (s t : CPU) (order : Nat) : Prop where
  path : ∃ events : List (List Access), events.length ≤ stepBound order ∧ LinkedReplay base s events t
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  status : t.reg 10#5 = 0
  saved : ∀ i : Fin 13, t.reg (saved[i.val]?.getD 0) = s.reg (saved[i.val]?.getD 0)
  written : Prefix t.mem (s.reg 11#5) order order

theorem finish {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    (r : LoopEnd base s t order) : Returned base s (runCode exit t) order := by
  obtain ⟨_, bound, walk⟩ := r.path
  refine ⟨⟨_, by simp only [List.length_append, observations_length, stepBound]; have len : exit.length ≤ 19 := (by decide); omega, walk.append (finish_path c r)⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [exit_effect]
  · change (cleared t).mem.read64 ((cleared t).reg 2#5 + 80#64) &&& (-2#64) = _
    rw [show (cleared t).mem.read64 ((cleared t).reg 2#5 + 80#64) = s.reg 1#5 from saved_word c r 0]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ c.returnAlign
  · change ((restoredWords 80 (cleared t)).put 2#5 ((cleared t).reg 2#5 + 192#64)).reg 2#5 = _
    rw [reg_put, if_pos rfl]
    have sp : (cleared t).reg 2#5 = locals s := by
      unfold cleared
      rw [Crypto.RISCV64.reg_advance, reg_put, if_neg (by decide : (2#5 : Reg) ≠ 10#5), if_neg (by decide : (2#5 : Reg) ≠ 0)]
      exact r.stack
    rw [sp, locals, BitVec.sub_add_cancel]
    rfl
  · have keep (u : CPU) : (afterFrame 80 u).reg 10#5 = u.reg 10#5 := by
      simp (config := {decide := true}) [afterFrame, restoredWords, saved, loadWord, CPU.reg, CPU.put]
    rw [keep]
    unfold cleared
    rw [Crypto.RISCV64.reg_advance, reg_put]
    rfl
  · intro i
    exact (restore_reg (cleared t) i).trans (saved_word c r i)
  · exact r.written

theorem serial {base : Addr} {s : CPU} {order : Nat} (c : ScopedInvocation base s order) :
    ∃ out, Returned base s out order := by
  obtain ⟨initial, start⟩ := start_loop c
  have positive : 1 ≤ order := by
    obtain ⟨k, _, _, rfl⟩ := c.validOrder
    exact Nat.two_pow_pos k
  have fits : order ≤ 2 ^ 32 := by
    obtain ⟨k, _, upper, rfl⟩ := c.validOrder
    exact Nat.pow_le_pow_right (by decide) upper
  obtain ⟨last, loop⟩ := run_loop c start (by decide) positive fits
  exact ⟨_, finish c.toInvocation loop⟩

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
