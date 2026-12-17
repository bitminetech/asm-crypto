import Proofs.KzgComputeCellsAndKzgProofs.X86Route
import Proofs.KzgFk20.X86Equal
import Proofs.KzgComputeCellsAndKzgProofs.X86Transfer
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

open Crypto.Baseline (Address Region BorrowScope CallAccess)
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Kzg (TrustedSetup)
open X86 (Cpu Val canonical)
open Crypto.Kzg.Fk20.X86_64 (Session request layoutAt)
open Crypto.Kzg.BatchInverse (Stack)

variable {rom : Region → Prop}
variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size} {st : TrustedSetup} {w : Session} {b : Bool}


open Crypto.Kzg.Fk20.X86_64.Session (Installed Protected)

def unitAddress (base : Val) := fk20Base base + BitVec.ofNat 64 5736

structure Mount (c : Invocation rom profile base s size) : Prop where
  constant : Fixed rom profile base s ⟨unitAddress base,48⟩
  alignment : (unitAddress base).toNat % 8 = 0
  target : canonical (fk20Base base) = true

namespace Mount
variable (a : Mount c)
include a in
theorem pool (fit : required ≤ size) :
    Crypto.Kzg.Fk20.Pool (buffers s size).fk (reserve s) (unitAddress base) := by
  have r := (c.parent fit).ready
  refine ⟨c.mapping.constantsValid _ a.constant,a.alignment,?_,?_⟩
  · intro p hit
    exact c.mapping.constantsApart _ a.constant p (.inl (c.child_inside p hit.2)) hit.1
  · intro p hp write
    apply c.mapping.constantsApart _ a.constant p _ hp
    rcases write with work | cells | ps
    · exact .inr (.inl (r.arena_inside p work))
    · exact .inr (.inr (.inl cells))
    · exact .inr (.inr (.inr ps))

def region (c : Invocation rom profile base s size) : BorrowScope where
  shared p := (buffers s size).fk.shared p ∨ ∃ r, retained c r ∧ r.Contains p
  exclusive p := (buffers s size).fk.writable p ∨ (reserve s).area.Contains p

def adx : Profile → Bool
  | .baseline => false
  | .sha => true

def world (a : Mount c) (fit : required ≤ size) : Session where
  req := (buffers s size).fk
  frame := reserve s
  base := fk20Base base
  layout := c.child_layout fit
  pool := a.pool fit
  adx := adx profile
  auth _ := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict c.authority (region c)

theorem site (a : Mount c) (fit : required ≤ size) : Site c (a.world fit) :=
  ⟨rfl,rfl,rfl⟩
end Mount

/-- The setup is public. Installation quantifies over arbitrary caller data and registers;
only the unchanged linked image and the child stack address identify its loader context. -/
structure Library (c : Invocation rom profile base s size) (st : TrustedSetup) : Prop where
  setup : (buffers s size).fk.Setup st (Crypto.X86_64.byteView s.mem)
  mount : required ≤ size → Mount c
  loaded : ∀ (fit : required ≤ size) (u : Cpu), SameImage rom profile base s u →
    u.regs.get .rsp = localStack s → Installed (retained c) ((mount fit).world fit) false u
  code : ∀ (fit : required ≤ size), Protected (retained c) ((mount fit).world fit)

namespace Library
variable (lib : Library c st)

abbrev world (lib : Library c st) (fit : required ≤ size) := (lib.mount fit).world fit

theorem site (lib : Library c st) (fit : required ≤ size) : Site c (lib.world fit) :=
  (lib.mount fit).site fit

end Library
#print axioms Mount.pool

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
