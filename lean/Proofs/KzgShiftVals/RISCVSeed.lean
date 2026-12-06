import Proofs.KzgShiftVals.RISCVEnter
import Proofs.BlsG1Neg.RISCV64CopyLoop
import Proofs.RISCV64.RegionPermissions

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Access Addr CPU InRegion)
open Crypto.Poly1305.RISCV64 (DataGrants dataGrants_append execute)
open Crypto.BlsG1Neg (copiedMemory copyRegion copied_words_memory)
open Crypto.BlsG1Neg.RISCV64 (copyIterations copy_word_effect copy_iterations)
open Crypto.ARM64.Imported (canRead_write64 canWrite_write64)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

private theorem word_grants (s : CPU)
    (source : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (target : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants copyWord s := by
  have read : (Access.read (s.reg 29#5 + 0#64) .double).permitted s.mem = true := by
    simpa only [BitVec.add_zero] using source
  have write : (Access.write (s.reg 30#5 + 0#64) .double).permitted s.mem = true := by
    simpa only [BitVec.add_zero] using target
  refine ⟨(Bool.and_true _).trans read, ?_, rfl, rfl, rfl, rfl, trivial⟩
  let load := Crypto.X25519.Add.RISCV64.scalar (.load .double 28 29 0) 4
  have stepped : load.step s = (s.advance 4).put 28#5 (s.mem.read64 (s.reg 29#5 + 0#64)) := rfl
  change ((Access.write ((load.step s).reg 30#5 + 0#64) .double).permitted (load.step s).mem && true) = true
  rw [Bool.and_true, stepped, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  exact write

private theorem repeat_grants (n : Nat) (s : CPU)
    (reads : ∀ i < n, (Access.read (s.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (writes : ∀ i < n, (Access.write (s.reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants (copyIterations n) s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    have zero : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [copyIterations, dataGrants_append]
    refine ⟨word_grants s ?_ ?_, ?_⟩
    · simpa only [Nat.mul_zero, zero, BitVec.add_zero] using reads 0 (by omega)
    · simpa only [Nat.mul_zero, zero, BitVec.add_zero] using writes 0 (by omega)
    obtain ⟨mem, src, dst, _, _⟩ := copy_word_effect s
    have off (p : Addr) (i : Nat) :
        p + 8#64 + BitVec.ofNat 64 (8 * i) = p + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (8#64)]
    apply ih
    · intro i fit
      rw [src, mem, off]
      have granted := Bool.and_eq_true_iff.mp (reads (i + 1) (by omega))
      exact Bool.and_eq_true_iff.mpr ⟨granted.1, canRead_write64 _ _ _ _ _ granted.2⟩
    · intro i fit
      rw [dst, mem, off]
      simpa only [Access.permitted, canWrite_write64] using writes (i + 1) (by omega)

theorem seed_grants (s : CPU)
    (sourceAligned : (s.reg 29#5).toNat % 8 = 0) (stackAligned : (s.reg 30#5).toNat % 8 = 0)
    (sourceRead : s.mem.canRead (s.reg 29#5) 32 = true)
    (stackWrite : s.mem.canWrite (s.reg 30#5) 32 = true) : DataGrants (copyIterations 4) s := by
  have inside (p : Addr) (i : Nat) (fit : i < 4) :
      InRegion p 32 (p + BitVec.ofNat 64 (8 * i)) .double :=
    ⟨8 * i, by change 8 * i + 8 ≤ 32; omega, by change (8 * i) % 8 = 0; omega, rfl⟩
  exact repeat_grants 4 s
    (fun i fit => (inside _ i fit).permitted_read sourceAligned sourceRead)
    (fun i fit => (inside _ i fit).permitted_write stackAligned stackWrite)

def seeded (s : CPU) : CPU := execute (copyIterations 4) s

theorem seed_memory (s : CPU) (count : s.reg 7#5 = 4#64)
    (sourceValid : (⟨s.reg 29#5, 32⟩ : Region).Valid) (stackValid : (⟨s.reg 30#5, 32⟩ : Region).Valid)
    (separate : (⟨s.reg 29#5, 32⟩ : Region).Disjoint ⟨s.reg 30#5, 32⟩) :
    (seeded s).mem = writeLimbs s.mem (s.reg 30#5) (readLimbs s.mem (s.reg 29#5)) := by
  have effect := copy_iterations 4 s (by decide) count
  rw [seeded, effect.memory, copied_words_memory 4 s.mem (s.reg 29#5) (s.reg 30#5) sourceValid stackValid separate]
  simp [writeLimbs, writeWords, wordAt, readLimbs, BitVec.add_assoc]

end Crypto.Kzg.ShiftVals.RISCV64
