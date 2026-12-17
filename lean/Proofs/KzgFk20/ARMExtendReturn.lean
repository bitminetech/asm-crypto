import Proofs.KzgComputeCells.ARMExtendRun
import Proofs.KzgFk20.ARMExtendRun
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.ExtendedCells.ARM64 (coeff poly output table scope fixedRegions)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.ARM64 (nested nested_holds history_keeps history_permissions history_readable)

open Crypto.BlsFp6Mul.RISCV64 (restrictPerm restricted_read restricted_write)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

noncomputable abbrev borrow (rom : Region → Prop) (w : Session) (s : State) := Crypto.BlsFp12Mul.ARM64.view (w.area rom) s

theorem owned_cell {p : Address} (hp : (w.area rom).exclusive p) :
    (view (borrow rom w s)).cells p = (view s).cells p := by
  change (restrictMem (w.area rom) (view s)).cells p = _
  simp [restrictMem,restrictPerm,show (w.area rom).protected p from .inr hp,hp]

theorem borrow_fixed (h : Fixed w.req (view s) (view t)) :
    Fixed w.req (view (borrow rom w s)) (view (borrow rom w t)) := by
  intro p hit
  change (restrictMem _ (view t)).cells p = (restrictMem _ (view s)).cells p
  simp only [restrictMem,h p hit]

theorem borrow_inputs (h : w.req.Inputs st (view s)) :
    w.req.Inputs st (view (borrow rom w s)) := by
  change w.req.Inputs st (restrictMem (w.area rom) (view s))
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · simpa only [G1Fft.Canonical,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,
      restricted_read64] using h.setup.data
  · simpa only [G1Fft.Curve,G1Fft.cells,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,
      restricted_read64] using h.setup.curve
  · simpa only [G1Fft.cells,Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,
      restricted_read64] using h.setup.value
  · simpa only [Fft.Canonical,Fft.cells,residue,readLimbs,restricted_read64] using h.coeff

theorem borrow_coefficients (rom : Region → Prop) (w : Session) (s : State) :
    w.req.coefficients (view (borrow rom w s)) = w.req.coefficients (view s) := by
  change w.req.coefficients (restrictMem (w.area rom) (view s)) = _
  simp only [Request.coefficients,Fft.values,Fft.cells,residue,readLimbs,restricted_read64]

theorem shared_separate (l : Layout w.req w.frame) (p : Address) (h : w.req.shared p) :
    ¬(w.area rom).exclusive p := fun e => e.elim (l.valid.fixed p h) (l.apart p (.inl h))

namespace Extension

variable {a : Extension rom w b st u}

theorem Ran.ret (h : a.Ran es t) : ChildReturn u t := by
  have r := h.result
  exact ⟨r.returns,r.abi.stack,r.live,congrFun r.abi.nonvolatile 1,congrFun r.abi.nonvolatile 2,congrFun r.abi.nonvolatile 3,congrFun r.abi.nonvolatile 4,congrFun r.abi.nonvolatile 5,congrFun r.abi.nonvolatile 6,congrFun r.abi.nonvolatile 7⟩

theorem Ran.shared (h : a.Ran es t) (p : Address) (hp : (w.area rom).shared p)
    (away : ¬(w.area rom).exclusive p) : (view t).cells p = (view u).cells p :=
  h.keeps p (.inl hp) (mt (a.route.exclusive p) away)

theorem Ran.fixed (h : a.Ran es t) : Fixed w.req (view u) (view t) :=
  fun p hp => h.shared p (.inl hp) (shared_separate w.layout p hp)

theorem Ran.saved (h : a.Ran es t) (p : Address) (hp : w.frame.savedArea.Contains p) :
    (view t).cells p = (view u).cells p := by
  have stack := w.layout.saved p hp
  apply h.keeps p (.inr (.inr stack))
  intro ex
  rcases a.gate.footprint a.config p ex with child|scratch|out
  · exact w.layout.callee_saved p ⟨child,hp⟩
  · exact w.layout.apart p (.inr (.inl scratch)) stack
  · exact w.layout.apart p (.inr (.inr (.inl out))) stack

theorem Ran.cells (h : a.Ran es t) :
    Cells w.req (view (borrow rom w t)) (view (borrow rom w t)) := by
  have value := h.result.value
  rw [a.gate.coeff_area,a.gate.poly_area,a.gate.table_area,a.gate.output_area] at value
  have c : Cells w.req (view u) (view t) := Request.cell_result value
  have after := c.keep w.layout.valid
    (t := view (borrow rom w t)) (fun p hp => owned_cell (rom := rom) (w := w) (.inl (.inr (.inl hp))))
  rw [Cells,borrow_coefficients,h.fixed.coefficients w.layout.valid]
  exact after

#print axioms Ran.ret
#print axioms Ran.cells
end Extension

end Session

end Crypto.Kzg.Fk20.ARM64
