import Proofs.BlsPairingCheck.RISCVSeedTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.RISCV64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copy_prefix zero_prefix loop loop_succ loopObservations
  ReadWindow WriteWindow word_copy_grants word_zero_grants)
open Crypto.BlsMiller.RISCV64 (read_window write_window)
open Crypto.BlsMillerLoop.RISCV64 (seed_copy seed_clear)
open Crypto.RISCV64 (Addr)
open Crypto.BlsFp12Conjugate (copied_outside)

attribute [local irreducible] limbStage clearStage

theorem Cursor.seed (c : Cursor start sc l 44 0 l.count 0 s) (d : OneData start sc l) :
    Motion start sc l s (oneEvents s) (oneStage s) ∧ LimbProgress s ∧
    Cursor start sc l 98 0 l.count 0 (oneStage s) ∧ values (memory (oneStage s)) l.work = oneValue := by
  obtain ⟨pool,a⟩ := c.one_access d
  have e := c.active
  have v := e.access.frame
  have dest : seedDest s = l.work := c.ptrs.work
  have rights := a.first
  rw [← dest] at rights
  have w : Window (copiedRegion l.work 6) l.scratch := by
    have part := v.work_window.part 0 48 (by change _ ≤ 4608;decide) (by decide) (by decide)
    simpa [BlsFp12Conjugate.slice,Layout.scratch,copiedRegion] using part
  have tail := v.work_window.part 48 528 (by change _ ≤ 4608;decide) (by decide) (by decide)
  obtain ⟨front,h⟩ := limb_path e.placed c.pc e.perm e.code
    (by rw [dest];exact w.inside) rights (by rw [dest];exact v.workAligned) pool.aligned
  have next : (limbStage s).pc = start.pc + BitVec.ofNat 64 78 := by
    rw [h.pc,c.pc,BitVec.add_assoc]
    rfl
  have dst : seedDest (limbStage s) = l.work := (c.ptrs.carry h.kept).work
  have valid := a.tail
  rw [← dst] at valid
  have mem : memory (limbStage s) = copyWords (memory s) l.work (oneBase start.pc) 6 := by
    rw [← dest]
    exact h.mem
  have kept : Keeps l (stack start).full (memory s) (memory (limbStage s)) := by
    rw [mem]
    exact fun p no => copied_outside _ _ _ _ w.valid p (fun hit => no (.inl (w.inside p hit)))
  have ready := e.placed.keep e.code front.permissions kept
  obtain ⟨back,g⟩ := clear_path ready next (e.perm.preserved front.permissions) e.code
    (by rw [dst];exact tail.inside) valid (by rw [dst];exact fun p hit => front.write p (a.clear p hit))
    (by rw [dst];exact tail.aligned)
  have effect := h.thenBlock g
  have run : Path start sc s (oneEvents s) (oneStage s) := front.append back
  have out : memory (oneStage s) = initializeOne (memory s) l.work (oneBase start.pc) := by
    rw [initializeOne,← mem,← dst]
    exact g.mem
  obtain ⟨imp,val⟩ := pool.seed v e.fits out
  have fixed : Preserved s (oneStage s) :=
    ⟨effect.stack,effect.kept.s3,effect.kept.s4⟩
  have step : Motion start sc l s (oneEvents s) (oneStage s) :=
    ⟨run,e.advance run fixed imp.keeps,fixed,imp⟩
  refine ⟨step,⟨_,h⟩,c.advance step ?_ (c.ptrs.carry effect.kept),val⟩
  rw [oneStage,effect.pc,c.pc,BitVec.add_assoc]
  rfl

#print axioms Cursor.seed

end Crypto.BlsPairingCheck.RISCV64
