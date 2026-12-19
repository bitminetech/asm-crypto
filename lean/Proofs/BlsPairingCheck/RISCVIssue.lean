import Proofs.BlsPairingCheck.RISCVPublish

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

def issued (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations publish s)

theorem Cursor.issue (h : Cursor start sc l 400 i n k s) :
    let t := runDecoded publish s
    Path start sc s (issued s) t ∧ Active start sc l t ∧ Preserved s t ∧
    t.pc = start.pc + 408#64 ∧
    memory t = (memory s).write64 l.valid (if zeroFlag s then 1 else 0) := by
  have a := h.active
  have ptr := h.ptrs.output
  have v := a.access.frame
  have write := fun p hit => a.access.writes p (.inl hit)
  have can : s.mem.canWrite l.valid 8 = true := by
    simpa [Layout.output] using caller_region_write _ _ v.output write 0 8 (by change 0+8 ≤ 8;decide)
  have grants : DataGrants publish s := by
    refine ⟨rfl,?_,trivial⟩
    have grant : (Crypto.RISCV64.Access.write (s.reg 19 + 0#64) .double).permitted s.mem = true := by
      rw [ptr]
      simp [Crypto.RISCV64.Access.permitted,Width.bytes,can,v.validAligned]
    refine Bool.and_eq_true_iff.mpr ⟨?_,rfl⟩
    simpa (config := {decide := true}) [Op.step,CPU.advance,CPU.put,CPU.reg] using grant
  have eff := publish_effect (l := l) ptr
  have run : Path start sc s (issued s) (runDecoded publish s) :=
    fragment_exact a.placed a.perm publish_checked h.pc grants
  have placed : Placed start (runDecoded publish s) := by
    refine ⟨?_,?_,a.placed.even⟩
    · intro piece j hj
      have same : Preserves l (stack start).full (memory s) (memory (runDecoded publish s)) := by
        rw [eff.2.2]
        exact fun p away => outside_store _ _ v.output p (fun bad => away (.inl bad))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (same _ (a.code piece j hj)))).trans
        (a.placed.image piece j hj)
    · intro piece
      simp only [Arm64.Memory.canExec,allPerm_eq_of_perm run.permissions (·.x)]
      exact a.placed.exec piece
  refine ⟨run,⟨⟨v,fun q hit => run.read q (a.access.reads q hit),
    fun q hit => run.write q (a.access.writes q hit)⟩,placed,a.fits,eff.1.stack.trans a.top,
    a.stackAligned,a.code,a.perm.preserved run.permissions,a.links⟩,eff.1,?_,eff.2.2⟩
  rw [eff.2.1,h.pc,BitVec.add_assoc]
  rfl

#print axioms Cursor.issue

end Crypto.BlsPairingCheck.RISCV64
