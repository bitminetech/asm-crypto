import Proofs.KzgComputeCellsAndKzgProofs.RISCVLaunch
import Proofs.KzgFk20.RISCVEqual

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

open Crypto.Baseline (Address Region BorrowScope CallAccess)
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Kzg.Fk20.RISCV64 (Session request layoutAt)
open Crypto.Kzg.BatchInverse (Stack)

variable {rom : Region → Prop}
variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation rom base s size} {st : TrustedSetup} {w : Session} {b : Bool}


def reserve (s : CPU) : Stack := ⟨localStack s,112,2480,112⟩

def retained (_ : Invocation rom base s size) (r : Region) : Prop :=
  Fixed rom base s r ∨ r = (buffers s size).input ∨ r = localFrame s

theorem Invocation.child_inside (c : Invocation rom base s size) :
    ∀ p, (reserve s).area.Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (s.reg 2#5 - 112#64) 2592).Contains p → _
  exact stack_child (used := 112) c.enough (by decide)

theorem Invocation.child_away (c : Invocation rom base s size) :
    (reserve s).area.Disjoint (localFrame s) := by
  change (stackRegion (s.reg 2#5 - 112#64) 2592).Disjoint _
  exact stack_separate (used := 112) c.enough (by decide)

theorem Invocation.child_layout (c : Invocation rom base s size) (fit : required ≤ size) :
    Crypto.Kzg.Fk20.Layout (buffers s size).fk (reserve s) := by
  have r := (c.parent fit).ready
  refine ⟨r.child_valid,r.child_aligned c.mapping.cellsAlignment,⟨?_,by change 112 ≤ 112; decide⟩,?_,?_⟩
  · have enough := c.enough
    change 2592 ≤ (s.reg 2#5 - 112#64).toNat
    rw [BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat;omega)]
    change 2592 ≤ (s.reg 2#5).toNat - 112
    omega
  · have enough := c.enough
    have align := c.stackAlign
    change (s.reg 2#5 - 112#64 - 112#64).toNat % 16 = 0
    rw [BitVec.sub_sub]
    change (s.reg 2#5 - 224#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le (by change 224 ≤ (s.reg 2#5).toNat;omega)]
    change ((s.reg 2#5).toNat - 224) % 16 = 0
    omega
  · rintro p ((setup|input)|work|out|proof) stack
    · exact c.mapping.stackSettings p ⟨c.child_inside p stack,setup⟩
    · exact c.mapping.stackStorage p ⟨c.child_inside p stack,r.poly_inside p input⟩
    · exact c.mapping.stackStorage p ⟨c.child_inside p stack,r.arena_inside p work⟩
    · exact c.mapping.stackOutput p ⟨c.child_inside p stack,out⟩
    · exact c.mapping.stackProof p ⟨c.child_inside p stack,proof⟩

structure Site (c : Invocation rom base s size) (w : Session) : Prop where
  req : w.req = (buffers s size).fk
  stack : w.frame = reserve s
  address : w.base = fk20Base base

theorem Site.route (q : Site c w) (fit : required ≤ size) :
    Delegated (scope rom base s size) (w.area (retained c)) := by
  have r := (c.parent fit).ready
  have sub := delegate_fk (fixed := Fixed rom base s) (rom := Fixed rom base s)
    r c.child_inside (fun _ a => a)
  constructor
  · intro p hp
    change w.req.shared p ∨ (∃ r, retained c r ∧ r.Contains p) at hp
    rw [q.req] at hp
    rcases hp with req | ⟨a, (fixed | rfl | rfl), hit⟩
    · exact sub.shared p (.inl req)
    · exact sub.shared p (.inr ⟨a,fixed,hit⟩)
    · exact .inl (.inl hit)
    · exact .inr (.inl (c.local_inside p hit))
  · intro p hp
    change w.req.writable p ∨ w.frame.area.Contains p at hp
    rw [q.req,q.stack] at hp
    exact sub.exclusive p hp

theorem Site.kept (q : Site c w) (p : Address) (h : (scope rom base s size).shared p) :
    (w.area (retained c)).shared p := by
  rcases h with input | setup | ⟨a,member,hit⟩
  · exact .inr ⟨_,.inr (.inl rfl),input⟩
  · apply Or.inl
    rw [q.req]
    exact .inl setup
  · exact .inr ⟨_,.inl member,hit⟩

theorem Site.adapt (q : Site c w) (args : Fk20Args base s u size) :
    w.req = request u ∧ w.frame = layoutAt u := by
  constructor
  · rw [q.req,request,args.setup,args.poly,args.arena,args.output,args.out]
    rfl
  · rw [q.stack,layoutAt,args.stack]
    rfl

#print axioms Invocation.child_layout
#print axioms Site.route

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
