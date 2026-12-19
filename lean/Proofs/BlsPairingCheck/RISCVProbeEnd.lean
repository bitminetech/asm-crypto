import Proofs.BlsPairingCheck.RISCVProbeFlag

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


variable {hit : Bool}

theorem Cursor.end_read (h : Cursor start sc l (compareAt q) i n k s) (v : (s.reg 5 == 0#64) = hit) :
    let t := runDecoded (probeFinish q) s
    Across start sc l i n k (probeNext q hit) s (endEvents q s) t ∧ zeroFlag t = hit := by
  obtain ⟨eff,flag⟩ := h.decide_probe v
  have grants : DataGrants (probeFinish q) s := by
    cases q
    · exact ⟨rfl,trivial⟩
    · exact ⟨rfl,trivial⟩
    · trivial
  have run : Path start sc s (endEvents q s) (runDecoded (probeFinish q) s) :=
    fragment_exact h.active.placed h.active.perm (probe_checked q).2.2 h.pc grants
  have imp : Impact l (stack start) (memory s) (memory (runDecoded (probeFinish q) s)) := by
    rw [eff.same]
    exact .refl _ _ _
  have step : Motion start sc l s (endEvents q s) (runDecoded (probeFinish q) s) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  exact ⟨⟨step,eff.same,h.advance step eff.pc eff.ptrs⟩,flag⟩

theorem Cursor.end_public (h : Related start other) (a : Cursor start sc l (compareAt q) i n k s) (b : Cursor other rc l (compareAt q) i n k t)
    (_p : (s.reg 5 == 0#64) = hit) (_d : (t.reg 5 == 0#64) = hit) :
    endEvents q s = endEvents q t := by
  have eq := Cursor.common h a b
  have pc := eq.1

  cases s
  cases t
  simp only at pc
  subst_vars
  cases q <;> rfl

#print axioms Cursor.end_read
#print axioms Cursor.end_public

end Crypto.BlsPairingCheck.RISCV64
