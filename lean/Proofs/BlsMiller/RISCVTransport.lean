import Proofs.BlsMiller.RISCVView
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
namespace Crypto.BlsMiller.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement memoryEvent)
open Crypto.BlsG2Double (pointValue pointRegion)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFp6Mul.RISCV64 (view)

theorem output_agrees {scope : BorrowScope} {p : Addr} {s t : CPU}
    (holds : BorrowAgreement scope.protected s t) (valid : (pointRegion p).Valid)
    (held : ∀ addr, (pointRegion p).Contains addr → scope.protected addr) :
    pointValue t.mem p = pointValue s.mem p := by
  have read (i : Fin 3) :
      (readFp2 t.mem (p + BitVec.ofNat 64 ((96 : Nat) * (i : Nat)))).values =
      (readFp2 s.mem (p + BitVec.ofNat 64 ((96 : Nat) * (i : Nat)))).values := by
    have fit : (96 : Nat) * (i : Nat)+96 ≤ (pointRegion p).bytes := by change _ ≤ 288; have := i.isLt; omega
    have pair := slice_valid _ _ _ valid fit (by decide : 0 < 96)
    apply congrArg Crypto.BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ pair
    intro addr hit
    exact (holds.memory addr (held addr (slice_inside _ _ _ valid fit (by decide) _ hit))).symm
  have zero := read 0
  change (readFp2 t.mem (p + 0#64)).values = (readFp2 s.mem (p + 0#64)).values at zero
  rw [BitVec.add_zero] at zero
  exact Prod.ext zero (Prod.ext (read 1) (read 2))

variable {k : Bool} {s : CPU} {l : Layout} {own : Nat}

theorem Resources.transport (c : Resources k s l own)
    {out : CPU} {es : List (List Access)}
    (path : Path k (clipped k s l own) (clipped k s l own) es out) :
    ∃ physical, Path k s s es physical ∧ out = view (scopeAt k s l own) physical ∧
      (∀ p, ¬(scopeAt k s l own).exclusive p → physical.mem.cells p = s.mem.cells p) ∧
      (∀ e ∈ es, ∀ a ∈ e, CallAccess (scopeAt k s l own) (memoryEvent a)) := by
  have rights := path.borrowed_accesses c.clip.authority
  have initial : clipped k s l own = view (scopeAt k s l own) s := rfl
  obtain ⟨physical,raw,viewed,unchanged⟩ := path.restore initial
  have placed : ∀ id : Image k, id.addr (clipped k s l own) = id.addr s := by
    intro id
    cases id <;> rfl
  exact ⟨physical,raw.rebase placed,viewed,unchanged,rights⟩

#print axioms output_agrees
#print axioms Resources.transport

end Crypto.BlsMiller.RISCV64
