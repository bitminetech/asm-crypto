import Proofs.KzgFk20.RISCVClose
import Proofs.KzgComputeCells.RISCVExtendRun
import Proofs.KzgFk20.RISCVExtendReturn
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Kzg.ExtendedCells.RISCV64 (coeff poly output table scope fixedRegion constants)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.RISCV64 (nested nested_holds history_keeps history_permissions history_readable)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.SailPort

open Crypto.BlsFp6Mul.RISCV64 (restrictPerm restricted_read restricted_write)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

/-- Loaded bytes and execution grants for the wrapper. -/
structure Wrapper (w : Session) (b : Bool) (s : CPU) : Prop where
  code : Crypto.RISCV64.Linked.Loaded (imagesAt w.base) s.mem
  exec : Crypto.Poly1305.RISCV64.CodeGrants Image.riscvInstructions w.base s

def SameImage (rom : Region → Prop) (s t : CPU) :=
  ∀ r, rom r → ∀ p, r.Contains p → (view t).cells p = (view s).cells p

structure Installed (rom : Region → Prop) (w : Session) (b : Bool) (s : CPU) : Prop where
  separate : ∀ p, (w.area rom).shared p → ¬(w.area rom).exclusive p
  one : rom ⟨w.source,48⟩
  wrapper : ∀ t, SameImage rom s t → w.Wrapper b t ∧ w.Wrapper b (borrow rom w t)
  extended : ∀ u : CPU, SameImage rom s u → u.pc = w.extendBase → u.reg 2#5 = w.frame.low →
    u.reg 10#5 = w.req.coeff → u.reg 11#5 = w.req.work →
    u.reg 12#5 = w.req.table.base → u.reg 13#5 = w.req.result →
    w.ExtendSetup b u ∧ Location rom w u
  images : ∀ t, SameImage rom s t → Images rom w b (view (borrow rom w t))

theorem Installed.protected (h : Installed rom w b s) (p : Address)
    (hp : available w.req w.frame p ∨ (Region.mk w.source 48).Contains p) : (w.area rom).protected p := by
  rcases hp with ((shared|ex)|stack)|one
  · exact .inl (.inl shared)
  · exact .inr (.inl ex)
  · exact .inr (.inr stack)
  · exact .inl (.inr ⟨_,h.one,one⟩)

structure Admission (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup) (s : CPU) : Prop where
  loaded : Installed rom w b s
  input : w.req.Inputs st (view s)
  start : w.Initial b (borrow rom w s)
  link : Link ⟨w,b,borrow rom w s,start⟩

namespace Admission
variable (c : Admission rom w b st s)

noncomputable def origin : Origin := ⟨w,b,borrow rom w s,c.start⟩

include c in
theorem opened : w.Opened b (borrow rom w s) (w.startState (borrow rom w s)) (w.startEvents (borrow rom w s)) :=
  c.start.opened

end Admission

namespace Extension
variable {a : Extension rom w b st u} {last : Machine}

theorem Ran.image (h : a.Ran es last t) (d : Installed rom w b s) (eq : SameImage rom s u) :
    SameImage rom s t := by
  intro r hr p hp
  have protected' : (w.area rom).shared p := .inr ⟨r,hr,hp⟩
  exact (h.shared p protected' (d.separate p protected')).trans (eq r hr p hp)

theorem Ran.ready (h : a.Ran es last t) (d : Installed rom w b s) (eq : SameImage rom s u) :
    w.Ready b (borrow rom w t) := by
  have image := (d.wrapper t (h.image d eq)).2
  refine ⟨image.code,image.exec,?_,?_⟩
  · intro p hp
    have hit := d.protected p hp
    exact restrict_byte_read hit (h.readable p hit (a.gate.ready.read p hp))
  · intro p hp
    apply restrict_byte_write (sc := w.area rom) (m := t.mem) hp
    have perm := h.permissions p (.inr hp)
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm] using a.gate.ready.write p hp

theorem Ran.resume (h : a.Ran es last t) (d : Installed rom w b s) (eq : SameImage rom s u) :
    w.Resume b st (borrow rom w t) := by
  obtain ⟨held,pc⟩ := a.gate.recover h.ret
  refine ⟨h.ready d eq,?_,pc,borrow_inputs (h.fixed.inputs w.layout.valid a.input),h.cells⟩
  exact ⟨held.stack,held.live,held.settings,held.coeff,held.work,held.result,held.proofs⟩

theorem Ran.continued (h : a.Ran es last t) (c : Admission rom w b st s)
    (eq : SameImage rom s u) (fixed : Fixed w.req (view s) (view u))
    (kept : Saved (borrow rom w s) u) :
    c.origin.Continued st (borrow rom w t) := by
  refine ⟨?_,borrow_fixed (rom := rom) (w := w) (fixed.trans h.fixed),h.resume c.loaded eq⟩
  · intro p hp
    have saved : w.frame.savedArea.Contains p := by rw [c.start.frame];exact hp
    have owned : (w.area rom).exclusive p := .inr (w.layout.saved p saved)
    exact (owned_cell (s := t) owned).trans ((h.saved p saved).trans (kept p hp))

#print axioms Ran.continued
end Extension

end Session

end Crypto.Kzg.Fk20.RISCV64
