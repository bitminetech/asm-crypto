import Proofs.KzgFk20.X86Close
import Proofs.KzgComputeCells.X86ExtendRun
import Proofs.KzgFk20.X86ExtendReturn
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
variable {s t o u : Cpu} {i j k off : Nat}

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

/-- Loaded bytes and execution grants for the wrapper. -/
structure Wrapper (w : Session) (b : Bool) (s : Cpu) : Prop where
  code : Crypto.X86_64.FieldReplay.loaded (instructions w.adx) w.base s
  rights : Crypto.Poly1305.X86_64.CodeAuthority (instructions w.adx) w.base (w.auth b)

def SameImage (rom : Region → Prop) (s t : Cpu) :=
  ∀ r, rom r → ∀ p, r.Contains p → (view t).cells p = (view s).cells p

structure Installed (rom : Region → Prop) (w : Session) (b : Bool) (s : Cpu) : Prop where
  separate : ∀ p, (w.area rom).shared p → ¬(w.area rom).exclusive p
  one : rom ⟨w.source,48⟩
  wrapper : ∀ t, SameImage rom s t → w.Wrapper b t ∧ w.Wrapper b (borrow rom w t)
  extended : ∀ u : Cpu, SameImage rom s u → u.rip = w.extendBase → u.regs.get .rsp = w.frame.low - 8#64 →
    u.regs.get .rdi = w.req.coeff → u.regs.get .rsi = w.req.work →
    u.regs.get .rdx = w.req.table.base → u.regs.get .rcx = w.req.result →
    w.ExtendSetup b u ∧ Location rom w u
  images : ∀ t, SameImage rom s t → Images rom w b (view (borrow rom w t))
  link : rom ⟨s.regs.get .rsp,8⟩
  linkValid : (Region.mk (s.regs.get .rsp) 8).Valid
  targets : Targets w

theorem Installed.protected (h : Installed rom w b s) (p : Address)
    (hp : available w.req w.frame p ∨ (Region.mk w.source 48).Contains p) : (w.area rom).protected p := by
  rcases hp with ((shared|ex)|stack)|one
  · exact .inl (.inl shared)
  · exact .inr (.inl ex)
  · exact .inr (.inr stack)
  · exact .inl (.inr ⟨_,h.one,one⟩)

structure Admission (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup) (s : Cpu) : Prop where
  loaded : Installed rom w b s
  input : w.req.Inputs st (view s)
  start : w.Initial b (borrow rom w s)
  link : Link ⟨w,b,borrow rom w s,start⟩

namespace Admission
variable (c : Admission rom w b st s)

noncomputable def origin : Origin := ⟨w,b,borrow rom w s,c.start⟩

include c in
theorem opened : w.Opened b (borrow rom w s) (w.startState (borrow rom w s)) (w.startEvents (borrow rom w s)) :=
  c.start.opened c.loaded.targets

end Admission

namespace Extension
variable {a : Extension rom w b st u}

theorem Ran.image (h : a.Ran es t) (d : Installed rom w b s) (eq : SameImage rom s u) :
    SameImage rom s t := by
  intro r hr p hp
  have protected' : (w.area rom).shared p := .inr ⟨r,hr,hp⟩
  exact (h.shared p protected' (d.separate p protected')).trans (eq r hr p hp)

theorem Ran.ready (h : a.Ran es t) (d : Installed rom w b s) (eq : SameImage rom s u) :
    w.Ready b (borrow rom w t) := by
  have image := (d.wrapper t (h.image d eq)).2
  exact ⟨image.code,image.rights,a.gate.ready.read,a.gate.ready.write⟩

theorem Ran.resume (h : a.Ran es t) (d : Installed rom w b s) (eq : SameImage rom s u) :
    w.Resume b st (borrow rom w t) := by
  obtain ⟨held,pc⟩ := a.gate.recover h.ret
  refine ⟨h.ready d eq,?_,pc,borrow_inputs (h.fixed.inputs w.layout.valid a.input),h.cells⟩
  exact ⟨held.stack,held.live,held.settings,held.coeff,held.work,held.result,held.proofs⟩

theorem Ran.continued (h : a.Ran es t) (c : Admission rom w b st s)
    (eq : SameImage rom s u) (fixed : Fixed w.req (view s) (view u))
    (kept : Saved (borrow rom w s) u) :
    c.origin.Continued st (borrow rom w t) := by
  refine ⟨?_,borrow_fixed (rom := rom) (w := w) (fixed.trans h.fixed),h.resume c.loaded eq,?_⟩
  · intro p hp
    have saved : w.frame.savedArea.Contains p := by rw [c.start.frame];exact hp
    have owned : (w.area rom).exclusive p := .inr (w.layout.saved p saved)
    exact (owned_cell (s := t) owned).trans ((h.saved p saved).trans (kept p hp))

  · change t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)
    rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    apply h.image c.loaded eq _ c.loaded.link
    exact caller_region_contains_offset _ c.loaded.linkValid i.val i.isLt

#print axioms Ran.continued
end Extension

end Session

end Crypto.Kzg.Fk20.X86_64
