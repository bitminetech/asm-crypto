import Proofs.BlsPairingCheck.RISCVTravel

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
open Crypto.BlsMillerLoop (Acc record)
open EthLib.Cryptography.Bls (Fp12)

theorem ChildEntry.mul_bounds (h : ChildEntry start sc l i k .mul s) :
    Grants (BlsFp12MulStandard.RISCV64.inputArea s) (BlsFp12MulStandard.RISCV64.outputArea s) (BlsFp12MulStandard.RISCV64.frame s) (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) ∧
    Grants (BlsFp12MulStandard.RISCV64.otherArea s) (BlsFp12MulStandard.RISCV64.outputArea s) (BlsFp12MulStandard.RISCV64.frame s) (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
  have a : MulArgs l s := h.args
  rw [a.areas.1,a.areas.2.1,a.areas.2.2,mul_stack,h.stack]
  exact h.access.mul h.fits (by change 3104 ≤ 3840;decide)

theorem ChildEntry.mul_writes (h : ChildEntry start sc l i k .mul s) (p : Word)
    (hit : (BlsFp12MulStandard.RISCV64.scope s).exclusive p) : internal l (stack start).full p := by
  have a : MulArgs l s := h.args
  change (BlsFp12MulStandard.RISCV64.outputArea s).Contains p ∨ (BlsFp12MulStandard.RISCV64.frame s).Contains p at hit
  rw [a.areas.2.2,mul_stack,h.stack] at hit
  exact hit.imp (h.access.frame.temp_in p)
    (Stack.child_in h.fits (by change 3104 ≤ 3840;decide) p)


theorem MulArgs.canonical_input {f : Fp12} (a : MulArgs l s) (h : Acc (memory s) l.work f) :
    ∀ j : Fin 2, (BlsFp12MulStandard.coefficients (BlsFp12MulStandard.RISCV64.layout s) s.mem .input j).canonical := by
  rw [← a.left] at h
  exact h.canonical


theorem MulArgs.canonical_other {f : Fp12} (a : MulArgs l s) (h : Acc (memory s) l.queue f) :
    ∀ j : Fin 2, (BlsFp12MulStandard.coefficients (BlsFp12MulStandard.RISCV64.layout s) s.mem .other j).canonical := by
  rw [← a.right] at h
  exact h.canonical

theorem ChildEntry.mul_ram (h : ChildEntry start sc l i k .mul s) (ram : RAM l (stack start)) :
    BlsFpPow.RISCV64.Standard.Window (BlsFp12MulStandard.RISCV64.inputArea s) ∧
    BlsFpPow.RISCV64.Standard.Window (BlsFp12MulStandard.RISCV64.otherArea s) ∧
    BlsFpPow.RISCV64.Standard.Window (BlsFp12MulStandard.RISCV64.outputArea s) := by
  have a : MulArgs l s := h.args
  rw [a.areas.1,a.areas.2.1,a.areas.2.2]
  have f := h.access.frame
  exact ⟨⟨f.acc,f.workAligned,ram.scratch.1,by have := ram.scratch.2;change l.work.toNat + 576 ≤ _;omega⟩,
    ⟨f.conjugate.valid,f.conjugate.aligned,ram.scratch.offset (k := 1152) (size := 576) (by decide) (by decide)⟩,
    ⟨f.temp,f.temp_window.aligned,ram.scratch.offset (k := 576) (size := 576) (by decide) (by decide)⟩⟩

#print axioms ChildEntry.mul_bounds
#print axioms ChildEntry.mul_writes
#print axioms MulArgs.canonical_input
#print axioms MulArgs.canonical_other
#print axioms ChildEntry.mul_ram

end Crypto.BlsPairingCheck.RISCV64
