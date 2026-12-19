import Proofs.BlsPairingCheck.RISCVLength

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
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)

open Crypto.ARM64.Imported (caller_region_write)

def lengthEvents (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations lengthCode s)

theorem Active.header {answer : Bool} {f : Fp12} (h : Active start sc l s)
    (v : Travel start l s) (pc : s.pc = start.pc + 298#64) (ptr : Pointers l i 0 0 s)
    (scan : Scan l answer [] (memory s) f []) :
    let t := runDecoded lengthCode s
    Motion start sc l s (lengthEvents s) t ∧ Before start sc l i 0 0 .final t ∧ LastInput l answer f t := by
  have win := h.access.frame.length_word
  have write := fun p hit => h.access.writes p (.inr (.inl (win.inside p hit)))
  have can : s.mem.canWrite l.queue 8 = true := by
    simpa using caller_region_write _ _ win.valid write 0 8 (by change 0+8 ≤ 8; decide)
  have grants : DataGrants lengthCode s := by
    refine ⟨rfl,rfl,?_,trivial⟩
    have grant : (Crypto.RISCV64.Access.write (s.reg 18 + 1152#64) .double).permitted s.mem = true := by
      rw [ptr.work]
      change (Crypto.RISCV64.Access.write l.queue .double).permitted s.mem = true
      simp [Crypto.RISCV64.Access.permitted,Width.bytes,can,show l.queue.toNat % 8 = 0 from win.aligned]
    refine Bool.and_eq_true_iff.mpr ⟨?_,rfl⟩
    simp only [scalar_step,Instruction.step,CPU.advance,CPU.put]
    simpa (config := {decide := true}) [CPU.reg] using grant
  have checked : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment Image.riscvInstructions 298 lengthCode = true := by
    decide +kernel
  have eff := length_effect ptr
  have run : Path start sc s (lengthEvents s) (runDecoded lengthCode s) :=
    fragment_exact h.placed h.perm checked pc grants
  have imp := stored_impact h.access.frame h.fits win eff.2.2.1
  have step : Motion start sc l s (lengthEvents s) (runDecoded lengthCode s) :=
    ⟨run,h.advance run eff.1 imp.keeps,eff.1,imp⟩
  have last := scan.header h.access.frame eff.2.2.1
  refine ⟨step,⟨step.active,step.travel v,?_,eff.2.2.2⟩,last.1,last.2⟩
  rw [eff.2.1,pc,BitVec.add_assoc]
  rfl

#print axioms Active.header

end Crypto.BlsPairingCheck.RISCV64
