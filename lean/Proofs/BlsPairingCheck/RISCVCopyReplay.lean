import Proofs.BlsPairingCheck.RISCVCopyBody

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

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}
open Crypto.RISCV64 (Branch)

open Crypto.ARM64.Imported (caller_region_read caller_region_write)

theorem Cursor.start_copy (h : Cursor start sc l 264 i n k s) :
    let t := runDecoded readyCopy s
    Motion start sc l s (startEvents s) t ∧ Cursor start sc l (copyAt 0) i n k t ∧
      memory t = memory s ∧ Index l 0 t := by
  have eff := setup_copy h.ptrs
  have grants : DataGrants readyCopy s := ⟨rfl,rfl,rfl,trivial⟩
  have run : Path start sc s (startEvents s) (runDecoded readyCopy s) :=
    fragment_exact h.active.placed h.active.perm copy_checked.1 h.pc grants
  have imp : Impact l (stack start) (memory s) (memory (runDecoded readyCopy s)) := by
    rw [eff.2.2.1]
    exact .refl _ _ _
  have step : Motion start sc l s (startEvents s) (runDecoded readyCopy s) :=
    ⟨run,h.active.advance run eff.1 imp.keeps,eff.1,imp⟩
  refine ⟨step,h.advance step ?_ eff.2.2.2.1,eff.2.2.1,eff.2.2.2.2⟩
  rw [eff.2.1,h.pc,BitVec.add_assoc]
  rfl

theorem Cursor.copy_rights (h : Cursor start sc l 274 i n k s) (idx : Index l j s) (hj : j < 72) :
    DataGrants wordCode s := by
  have p := h.active.access
  have r := p.frame.copy_src hj
  have w := p.frame.copy_dst hj
  have rd := fun q hit => p.reads q (.inr (.inr (.inl (r.inside q hit))))
  have wr := fun q hit => p.writes q (.inr (.inl (w.inside q hit)))
  have read : s.mem.canRead (word l.temp j) 8 = true := by
    simpa using caller_region_read _ _ r.valid rd 0 8 (by change 0+8 ≤ 8;decide)
  have write : s.mem.canWrite (word l.work j) 8 = true := by
    simpa using caller_region_write _ _ w.valid wr 0 8 (by change 0+8 ≤ 8;decide)
  apply word_grants
  · change (Crypto.RISCV64.Access.read (s.reg 29) .double).permitted s.mem = true
    rw [idx.src]
    simp [Crypto.RISCV64.Access.permitted,Width.bytes,read,
      show (word l.temp j).toNat % 8 = 0 from r.aligned]
  · change (Crypto.RISCV64.Access.write (s.reg 30) .double).permitted s.mem = true
    rw [idx.dst]
    simp [Crypto.RISCV64.Access.permitted,Width.bytes,write,
      show (word l.work j).toNat % 8 = 0 from w.aligned]

#print axioms Cursor.start_copy
#print axioms Cursor.copy_rights

end Crypto.BlsPairingCheck.RISCV64
