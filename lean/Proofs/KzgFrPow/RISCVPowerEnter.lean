import Proofs.KzgFrPow.RISCVInvocation

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256 (stackRegion_slice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (CodeGrants)

def powerFrame (s : CPU) : CPU := framed 96 s

def entryEvents (s : CPU) : List (List Access) := observations (frame 96) s

theorem power_saved_base (s : CPU) : (powerSaved s).base = s.reg 2#5 - 112#64 := by
  unfold powerSaved totalStack
  rw [stackRegion_slice _ _ _ _ (by decide)]

theorem power_save_valid {base : Addr} (c : Invocation base) : (powerSaved c.cpu).Valid :=
  regionSlice_valid _ 176 104 c.stack_extent (by change 280 ≤ 288; decide)

theorem power_save_contains {base : Addr} (c : Invocation base) (p : Addr) (h : (powerSaved c.cpu).Contains p) :
    (totalStack c.cpu).Contains p := regionSlice_inside _ 176 104 c.stack_extent (by change 280 ≤ 288; decide) p h

theorem power_frame_sp (s : CPU) : (powerFrame s).reg 2#5 = s.reg 2#5 - 208#64 := by
  change (s.put 2#5 (stackBase 96 s)).reg 2#5 = _
  rw [Crypto.RISCV64.reg_put]
  rfl

theorem power_frame_reg (s : CPU) (r : Reg) (apart : r ≠ 2#5) :
    (powerFrame s).reg r = s.reg r := by
  change (s.put 2#5 (stackBase 96 s)).reg r = _
  rw [Crypto.RISCV64.reg_put, if_neg apart]
  split
  · rename_i h; subst r; exact (Crypto.RISCV64.reg_zero s).symm
  · rfl

theorem power_frame_pc {base : Addr} {s : CPU} (pc : s.pc = base) :
    (powerFrame s).pc = base + 0x1c#64 := congrArg (· + 28#64) pc

theorem saved_at (s : CPU) : stackBase 96 s + 96#64 = (powerSaved s).base := by
  rw [power_saved_base]
  change s.reg 2#5 - 208#64 + 96#64 = _
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.enter_frames {base : Addr} (c : Invocation base) :
    LinkedReplay base c.cpu (entryEvents c.cpu) (powerFrame c.cpu) := by
  have align : (powerSaved c.cpu).base.toNat % 8 = 0 := by
    rw [power_saved_base, BitVec.toNat_sub]
    have h := c.stackAligned
    change (2 ^ 64 - 112 + (c.cpu.reg 2#5).toNat) % 2 ^ 64 % 8 = 0
    omega
  have allowed (i : Fin 13) :
      (Access.write (stackBase 96 c.cpu + BitVec.ofNat 64 (96 + 8 * i.val)) .double).permitted c.cpu.mem = true := by
    have fits : 8 * i.val + 8 ≤ (powerSaved c.cpu).bytes := by
      change 8 * i.val + 8 ≤ 104; have := i.isLt; omega
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 96 = 96#64 from rfl, saved_at]
    exact write_access c.cpu.mem _ (power_save_valid c) align
      (fun p h => c.stackWrite p (power_save_contains c p h)) (8 * i.val) (by omega) fits
  exact enter_path c.pc c.code (c.code_grants .power) allowed

def saveValue (s : CPU) (i : Nat) := s.reg (saved[i]?.getD 0)

private theorem fold_agrees {a b : Arm64.Memory → Nat → Arm64.Memory}
    (indices : List Nat) (m : Arm64.Memory) (agreement : ∀ i ∈ indices, ∀ m, a m i = b m i) :
    indices.foldl a m = indices.foldl b m := by
  induction indices generalizing m with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, agreement i List.mem_cons_self]
    apply ih
    intro j h
    exact agreement j (List.mem_cons_of_mem i h)

private theorem fold_writes (m : Arm64.Memory) (addr : Addr) (v : Nat → Addr) (n : Nat) :
    (List.range n).foldl (fun m i => m.write64 (addr + BitVec.ofNat 64 (8 * i)) (v i)) m =
      writeWords m addr v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl

set_option maxRecDepth 8192 in
theorem saved_words (s : CPU) :
    (powerFrame s).mem = writeWords s.mem (powerSaved s).base (saveValue s) 13 := by
  rw [← saved_at, ← fold_writes]
  have init : (s.put 2#5 (stackBase 96 s)).reg 2#5 = stackBase 96 s := by
    rw [Crypto.RISCV64.reg_put]; rfl
  change savedMemory 96 (s.put 2#5 (stackBase 96 s)) saved.zipIdx = _
  unfold savedMemory
  rw [init]
  have listed : saved.zipIdx = (List.range 13).map (fun i => (saved[i]?.getD 0, i)) := by decide +kernel
  rw [listed, List.foldl_map]
  have notStack : ∀ i : Fin 13, saved[i.val]?.getD 0 ≠ 2#5 := by decide +kernel
  apply fold_agrees
  intro i member m
  change m.write64 (stackBase 96 s + BitVec.ofNat 64 (96 + 8 * i))
    ((s.put 2#5 (stackBase 96 s)).reg (saved[i]?.getD 0)) =
      m.write64 (stackBase 96 s + 96#64 + BitVec.ofNat 64 (8 * i)) (saveValue s i)
  have same := power_frame_reg s (saved[i]?.getD 0) (notStack ⟨i, List.mem_range.mp member⟩)
  change (s.put 2#5 (stackBase 96 s)).reg (saved[i]?.getD 0) = _ at same
  rw [same, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem Invocation.entry_cell {base : Addr} (c : Invocation base) (p : Addr) (outside : ¬(totalStack c.cpu).Contains p) :
    (powerFrame c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have gap := caller_outside_delta _ (power_save_valid c) p (fun h => outside (power_save_contains c p h))
  rw [saved_words]
  exact writeWords_outside _ _ _ 13 _ gap

end Crypto.Kzg.FrPow.RISCV64
