import Proofs.KzgComputeCells.RISCVExtendRun
import Proofs.KzgFk20.RISCVInstalled
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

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

/-- The prologue runs with the caller's schedule. Only protected bytes
are compared with the local execution. -/
structure Joined (rom : Region → Prop) (w : Session) (v u : CPU) : Prop where
  pc : u.pc = v.pc
  stack : u.reg 2#5 = v.reg 2#5
  reg : ∀ i, u.reg i = v.reg i
  live : True
  cells : ∀ p, (w.area rom).protected p → (view (borrow rom w u)).cells p = (view v).cells p

theorem Joined.owned (a : Joined rom w v u) (p : Address) (hp : (w.area rom).exclusive p) :
    (view u).cells p = (view v).cells p :=
  (owned_cell (s := u) hp).symm.trans (a.cells p (.inr hp))

theorem Joined.ready (a : Joined rom w v u) (d : Installed rom w b s)
    (eq : SameImage rom s u) (h : w.Ready b v) : w.Ready b u := by
  have image := (d.wrapper u eq).1
  refine ⟨image.code,image.exec,?_,?_⟩
  · intro p hp
    have hit := d.protected p hp
    have all (i : Nat) (hi : i < 1) : (w.area rom).protected (p + BitVec.ofNat 64 i) := by
      obtain rfl : i = 0 := by omega
      simpa using hit
    rw [← restricted_read (m := u.mem) all]
    have cell : (restrictMem (w.area rom) u.mem).cells p = v.mem.cells p := a.cells p hit
    simpa only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Arm64.Memory.perm,Arm64.Memory.isLazyFree,cell] using h.read p hp
  · intro p hp
    have cell : u.mem.cells p = v.mem.cells p := a.owned p hp
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.perm,cell] using h.write p hp

theorem Joined.gate (a : Joined rom w v u) (d : Installed rom w b s)
    (eq : SameImage rom s u) (h : w.Opened b t v es) : w.Gate b u := by
  have p := h.push
  refine ⟨a.ready d eq p.ready,a.pc.trans p.pc,a.stack.trans p.stack,
    (a.reg _).trans p.ret,trivial,
    (a.reg _).trans h.input,(a.reg _).trans h.extended,(a.reg _).trans h.table,(a.reg _).trans h.output,
    (a.reg _).trans (p.settings.trans p.before.settings),
    (a.reg _).trans (p.coeff.trans p.before.coeff),
    (a.reg _).trans (p.work.trans p.before.work),
    (a.reg _).trans (p.result.trans p.before.result),
    (a.reg _).trans (p.proofs.trans p.before.proofs)⟩

structure AtGate (rom : Region → Prop) (w : Session) (b : Bool) (s u : CPU) : Prop where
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
    (env : Ambient rom w) (tick : Nat) {j : Machine} (board : ScalarBoard j) (state : StateAgrees j u) : Extension rom w b st u :=
  let a := h.gate
  let im := c.loaded.extended u h.same a.pc a.stack a.input a.extended a.table a.output
  ⟨a,im.1,im.2,h.fixed.inputs w.layout.valid c.input,env,tick,j,board,state⟩

#print axioms AtGate.extension
#print axioms Admission.atGate

end Session

end Crypto.Kzg.Fk20.RISCV64
