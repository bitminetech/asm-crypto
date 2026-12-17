import Proofs.KzgComputeCells.X86ExtendRun
import Proofs.KzgFk20.X86Installed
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

/-- The prologue runs with the caller's schedule. Only protected bytes
are compared with the local execution. -/
structure Joined (rom : Region → Prop) (w : Session) (v u : Cpu) : Prop where
  pc : u.rip = v.rip
  stack : u.regs.get .rsp = v.regs.get .rsp
  reg : ∀ i, u.regs.get i = v.regs.get i
  live : u.ms = v.ms
  cells : ∀ p, (w.area rom).protected p → (view (borrow rom w u)).cells p = (view v).cells p

theorem Joined.owned (a : Joined rom w v u) (p : Address) (hp : (w.area rom).exclusive p) :
    (view u).cells p = (view v).cells p :=
  (owned_cell (s := u) hp).symm.trans (a.cells p (.inr hp))

theorem Joined.ready (a : Joined rom w v u) (d : Installed rom w b s)
    (eq : SameImage rom s u) (h : w.Ready b v) : w.Ready b u := by
  have image := (d.wrapper u eq).1
  exact ⟨image.code,image.rights,h.read,h.write⟩

theorem Joined.gate (a : Joined rom w v u) (d : Installed rom w b s)
    (eq : SameImage rom s u) (h : w.Opened b t v es) : w.Gate b u := by
  have p := h.push
  refine ⟨a.ready d eq p.ready,a.pc.trans p.pc,a.stack.trans p.stack,
    ?_,a.live.trans p.live,
    (a.reg _).trans h.input,(a.reg _).trans h.extended,(a.reg _).trans h.table,(a.reg _).trans h.output,
    (a.reg _).trans (p.settings.trans p.before.settings),
    (a.reg _).trans (p.coeff.trans p.before.coeff),
    (a.reg _).trans (p.work.trans p.before.work),
    (a.reg _).trans (p.result.trans p.before.result),
    (a.reg _).trans (p.proofs.trans p.before.proofs)⟩

  rw [a.stack]
  refine Eq.trans ?_ p.ret
  rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  have inc := w.layout.good.link d.targets.room
  rw [p.stack]
  exact a.owned _ (.inr (w.layout.child _ (inc.inside _
    (caller_region_contains_offset _ inc.valid i.val i.isLt))))

structure AtGate (rom : Region → Prop) (w : Session) (b : Bool) (s u : Cpu) : Prop where
  same : SameImage rom s u
  fixed : Fixed w.req (view s) (view u)
  saved : Saved (borrow rom w s) u
  gate : w.Gate b u

theorem Admission.atGate (c : Admission rom w b st s)
    (a : Joined rom w (w.startState (borrow rom w s)) u)
    (frozen : ∀ p, (w.area rom).shared p → (view u).cells p = (view s).cells p) :
    AtGate rom w b s u := by
  have eq : SameImage rom s u := fun r hr p hp => frozen p (.inr ⟨r,hr,hp⟩)
  refine ⟨eq,fun p hp => frozen p (.inl hp),?_,a.gate c.loaded eq c.opened⟩
  intro p hp
  exact (a.owned p (.inr (c.start.saveArea p hp))).trans (c.opened.saved p hp)

def AtGate.extension (h : AtGate rom w b s u) (c : Admission rom w b st s)
    (env : Ambient rom w) (tick : Nat) : Extension rom w b st u :=
  let a := h.gate
  let im := c.loaded.extended u h.same a.pc a.stack a.input a.extended a.table a.output
  ⟨a,im.1,im.2,h.fixed.inputs w.layout.valid c.input,env,tick⟩

#print axioms AtGate.extension
#print axioms Admission.atGate

end Session

end Crypto.Kzg.Fk20.X86_64
