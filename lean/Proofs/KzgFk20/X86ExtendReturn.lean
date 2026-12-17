import Proofs.KzgComputeCells.X86ExtendRun
import Proofs.KzgFk20.X86ExtendRun
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.ExtendedCells.X86_64 (coeff poly output table scope incoming fixedRegions)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.X86_64 (nested nested_holds history_keeps)

open Crypto.BlsFp6Mul.RISCV64 (restrictPerm restricted_read restricted_write)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

noncomputable abbrev borrow (rom : Region → Prop) (w : Session) (s : Cpu) := s

theorem owned_cell {p : Address} (hp : (w.area rom).exclusive p) :
    (view (borrow rom w s)).cells p = (view s).cells p := by
  rfl

theorem borrow_fixed (h : Fixed w.req (view s) (view t)) :
    Fixed w.req (view (borrow rom w s)) (view (borrow rom w t)) := by
  exact h

theorem borrow_inputs (h : w.req.Inputs st (view s)) :
    w.req.Inputs st (view (borrow rom w s)) := by
  exact h

theorem borrow_coefficients (rom : Region → Prop) (w : Session) (s : Cpu) :
    w.req.coefficients (view (borrow rom w s)) = w.req.coefficients (view s) := by
  rfl

theorem shared_separate (l : Layout w.req w.frame) (p : Address) (h : w.req.shared p) :
    ¬(w.area rom).exclusive p := fun e => e.elim (l.valid.fixed p h) (l.apart p (.inl h))

namespace Extension

variable {a : Extension rom w b st u}

theorem Ran.ret (h : a.Ran es t) : ChildReturn u t := by
  have r := h.result
  exact ⟨r.link,r.stack,r.live,r.saved 0,r.saved 1,r.saved 2,r.saved 3,r.saved 4,r.saved 5⟩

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

end Crypto.Kzg.Fk20.X86_64
