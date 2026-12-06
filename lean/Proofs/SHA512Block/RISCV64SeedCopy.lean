import Proofs.SHA512Block.RISCV64BlockBoundaries

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside byte128_address_inj address_delta)

def seedCopyGuard : Op := scalar (.branch .eq 6 0 20#64) 4

def seedCopyMove : List Op :=
  [scalar (.load .byte 28 9 0) 4, scalar (.store .byte 28 7 0) 4,
    scalar (.addi 9 9 1#64) 2, scalar (.addi 7 7 1#64) 2, scalar (.addi 6 6 (-1#64)) 2,
    scalar (.jump (-18#64)) 2]

def seedCopyCycle := seedCopyGuard :: seedCopyMove
def seedCopyGuardImage := (Crypto.SHA512SeedImage.RISCV64.update.drop 53).take 1
def seedCopyMoveImage := (Crypto.SHA512SeedImage.RISCV64.update.drop 54).take 6

theorem seedCopy_decodes :
    seedCopyGuardImage.mapM decodeChunk = some [seedCopyGuard] ∧
      seedCopyMoveImage.mapM decodeChunk = some seedCopyMove := by decide +kernel

theorem seedCopyGuard_out (s : CPU) (finished : s.reg 6#5 = 0#64) :
    seedCopyGuard.step s = s.advance 20 := by
  simp [seedCopyGuard, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken,
    show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s, finished, CPU.advance]

theorem seedCopyGuard_more (s : CPU) (more : s.reg 6#5 ≠ 0#64) :
    seedCopyGuard.step s = s.advance 4 := by
  simp [seedCopyGuard, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken,
    show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s, more]

def afterSeedByte (s : CPU) : CPU :=
  let data := s.mem.read8 (s.reg 9#5)
  let loaded := s.put 28#5 (data.zeroExtend 64)
  let changed := loaded.write (s.mem.write8 (s.reg 7#5) data)
  ((changed.put 9#5 (s.reg 9#5 + 1#64)).put 7#5 (s.reg 7#5 + 1#64)).put
    6#5 (s.reg 6#5 - 1#64)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem seedCopyCycle_effect (s : CPU) (more : s.reg 6#5 ≠ 0#64) :
    execute seedCopyCycle s = afterSeedByte s := by
  rw [show seedCopyCycle = [seedCopyGuard] ++ seedCopyMove by rfl, execute_append,
    show execute [seedCopyGuard] s = seedCopyGuard.step s by rfl, seedCopyGuard_more s more]
  let loaded := (s.advance 8).put 28#5 ((s.mem.read8 (s.reg 9#5)).zeroExtend 64)
  let stored := (loaded.advance 4).write (s.mem.write8 (s.reg 7#5) (s.mem.read8 (s.reg 9#5)))
  let nextSource := (stored.advance 2).put 9#5 (s.reg 9#5 + 1#64)
  let nextTarget := (nextSource.advance 2).put 7#5 (s.reg 7#5 + 1#64)
  let nextCount := (nextTarget.advance 2).put 6#5 (s.reg 6#5 - 1#64)
  have loadStep : (scalar (.load .byte 28 9 0) 4).step (s.advance 4) = loaded := by
    change ((s.advance 4).advance 4).put 28#5
      (((s.advance 4).mem.read8 ((s.advance 4).reg 9#5 + 0#64)).zeroExtend 64) = _
    rw [Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_advance]
    simp [loaded, CPU.advance, BitVec.add_assoc]
  have storeStep : (scalar (.store .byte 28 7 0) 4).step loaded = stored := by
    change (loaded.advance 4).write
      (loaded.mem.write8 (loaded.reg 7#5 + 0#64) ((loaded.reg 28#5).setWidth 8)) = _
    simp (config := {decide := true}) [loaded, stored]
  have sourceStep : (scalar (.addi 9 9 1#64) 2).step stored = nextSource := by
    change (stored.advance 2).put 9#5 (stored.reg 9#5 + 1#64) = _
    simp (config := {decide := true}) [loaded, stored, nextSource]
  have targetStep : (scalar (.addi 7 7 1#64) 2).step nextSource = nextTarget := by
    change (nextSource.advance 2).put 7#5 (nextSource.reg 7#5 + 1#64) = _
    simp (config := {decide := true}) [loaded, stored, nextSource, nextTarget]
  have countStep : (scalar (.addi 6 6 (-1#64)) 2).step nextTarget = nextCount := by
    change (nextTarget.advance 2).put 6#5 (nextTarget.reg 6#5 + (-1#64)) = _
    simp (config := {decide := true}) [loaded, stored, nextSource, nextTarget, nextCount,
      BitVec.sub_eq_add_neg]
  simp only [seedCopyMove, execute, List.foldl_cons, List.foldl_nil, loadStep, storeStep, sourceStep,
    targetStep, countStep]
  have rip : nextCount.pc + (-18#64) = s.pc := by
    simp only [nextCount, nextTarget, nextSource, stored, loaded, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_advance, BitVec.add_assoc]
    simp
  change {nextCount with pc := nextCount.pc + (-18#64)} = afterSeedByte s
  rw [rip]
  rfl

def runSeedCopy (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute seedCopyCycle (runSeedCopy s n)

structure SeedCopyPrefix (s out : CPU) (n : Nat) : Prop where
  pc : out.pc = s.pc
  count : out.reg 6#5 = BitVec.ofNat 64 (32 - n)
  source : out.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 n
  target : out.reg 7#5 = s.reg 7#5 + BitVec.ofNat 64 n
  copied : ∀ i < n, out.mem.read8 (s.reg 7#5 + BitVec.ofNat 64 i) =
    s.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 i)
  outside : ∀ p, n ≤ (p - s.reg 7#5).toNat → out.mem.cells p = s.mem.cells p
  regs : ∀ r : Reg, r ≠ 6#5 → r ≠ 7#5 → r ≠ 9#5 → r ≠ 28#5 → out.reg r = s.reg r

private theorem afterSeedByte_keeps (s : CPU) (r : Reg)
    (count : r ≠ 6#5) (dst : r ≠ 7#5) (src : r ≠ 9#5) (tmp : r ≠ 28#5) :
    (afterSeedByte s).reg r = s.reg r := by
  unfold afterSeedByte
  rw [Crypto.RISCV64.reg_put, if_neg count, Crypto.RISCV64.reg_put, if_neg dst,
    Crypto.RISCV64.reg_put, if_neg src, Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, if_neg tmp]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

private theorem afterSeedByte_count (s : CPU) : (afterSeedByte s).reg 6#5 = s.reg 6#5 - 1#64 := by
  simp (config := {decide := true}) [afterSeedByte]

private theorem afterSeedByte_pointers (s : CPU) :
    (afterSeedByte s).reg 9#5 = s.reg 9#5 + 1#64 ∧
      (afterSeedByte s).reg 7#5 = s.reg 7#5 + 1#64 := by
  simp (config := {decide := true}) [afterSeedByte]

theorem runSeedCopy_result (s : CPU) (initial : s.reg 6#5 = 32#64)
    (disjoint : ∀ i < 32, 32 ≤ (s.reg 9#5 + BitVec.ofNat 64 i - s.reg 7#5).toNat)
    (n : Nat) (bound : n ≤ 32) : SeedCopyPrefix s (runSeedCopy s n) n := by
  have arithmetic : ∀ k : Fin 32, BitVec.ofNat 64 (32 - k.val) ≠ 0#64 ∧
      BitVec.ofNat 64 (32 - k.val) - 1#64 = BitVec.ofNat 64 (32 - (k.val + 1)) := by decide +kernel
  induction n with
  | zero =>
    refine ⟨rfl, initial, ?_, ?_, fun _ impossible => by omega, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    all_goals simp [runSeedCopy]
  | succ n ih =>
    let mid := runSeedCopy s n
    have kept := ih (by omega)
    have remaining : mid.reg 6#5 ≠ 0#64 := by
      rw [show mid.reg 6#5 = _ from kept.count]
      exact (arithmetic ⟨n, by omega⟩).1
    change SeedCopyPrefix s (execute seedCopyCycle mid) (n + 1)
    rw [seedCopyCycle_effect mid remaining]
    have shift := afterSeedByte_pointers mid
    have mem : (afterSeedByte mid).mem = mid.mem.write8 (s.reg 7#5 + BitVec.ofNat 64 n)
        (mid.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 n)) := by
      change mid.mem.write8 (mid.reg 7#5) (mid.mem.read8 (mid.reg 9#5)) = _
      rw [show mid.reg 7#5 = _ from kept.target, show mid.reg 9#5 = _ from kept.source]
    refine ⟨kept.pc, ?_, ?_, ?_, ?_, ?_, fun r a b c d => (afterSeedByte_keeps mid r a b c d).trans
      (kept.regs r a b c d)⟩
    · rw [afterSeedByte_count, show mid.reg 6#5 = _ from kept.count]
      exact (arithmetic ⟨n, by omega⟩).2
    · rw [shift.1, show mid.reg 9#5 = _ from kept.source, BitVec.add_assoc, BitVec.ofNat_add]
    · rw [shift.2, show mid.reg 7#5 = _ from kept.target, BitVec.add_assoc, BitVec.ofNat_add]
    · intro i hi
      rw [mem, read8_write8]
      by_cases last : i = n
      · subst i
        rw [if_pos rfl]
        exact Crypto.ARM64.Imported.read8_of_cell _ (kept.outside _ ((by omega : n ≤ 32).trans (disjoint _ (by omega))))
      · have distinct : s.reg 7#5 + BitVec.ofNat 64 i ≠ s.reg 7#5 + BitVec.ofNat 64 n :=
          fun equal => last ((byte128_address_inj (s.reg 7#5) ⟨i, by omega⟩ ⟨n, by omega⟩).mp equal)
        rw [if_neg distinct]
        exact kept.copied i (by omega)
    · intro p outside
      have distinct : p ≠ s.reg 7#5 + BitVec.ofNat 64 n := by
        intro eq
        rw [eq, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at outside
        omega
      rw [mem]
      exact (cells_write8_outside _ _ _ _ distinct).trans (kept.outside p (by omega))

end Crypto.SHA512Block.RISCV64
