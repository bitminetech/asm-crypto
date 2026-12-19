import Proofs.Secp256k1Verify.RISCVScalarContext
import Proofs.Secp256k1Verify.ScalarOrder

namespace Crypto.Secp256k1.Verify.RISCV64
open Sign (order)
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] scalarEntry scalarSetup scalarEvents leafOut leafTrace PowerStart.trace
attribute [local irreducible] scalarStep initialCells

structure ScalarCursor (base : BitVec 64) (n : Nat) (s : CPU) (v : Cell → Nat) : Prop where
  context : ScalarContext base (s.reg 2) (s.reg 25) s
  pc : s.pc = base + BitVec.ofNat 64 (scalarPC n)
  state : ScalarState s.mem (s.reg 2) n v

inductive ScalarPath (base : BitVec 64)  :
    Fin 8 → CPU → (Cell → Nat) → List (List Crypto.RISCV64.Access) → CPU → Prop where
  | leaf {j s v b} (run : LeafPath base j s v b) :
      ScalarPath base j s v (leafTrace j s) (leafOut j s)
  | power {s v t} (run : PowerPath base s v t) :
      ScalarPath base 1 s v run.start.trace t

variable {base s t v w events} {j : Fin 8}

theorem ScalarPath.result (p : ScalarPath base j s v events t) : ScalarResult base j s t v := by
  cases p with
  | leaf run => exact run.result
  | power run => exact run.result

theorem ScalarCursor.advance (h : ScalarCursor base j.val s v) (p : ScalarPath base j s v events t) :
    ScalarCursor base (j.val+1) t (scalarStep v j) := by
  have out := p.result
  refine ⟨?_,out.pc,?_⟩
  · rw [out.stack,out.pool]
    exact h.context.transfer out.update.outside out.window
  · rw [out.stack]
    exact out.state

theorem ScalarCursor.paired (h : ScalarCursor base j.val s v) (g : ScalarCursor base j.val t w)
    (stack : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    ∃ u z events, ScalarPath base j s v events u ∧ ScalarPath base j t w events z := by
  have p := h.context.access (j := j) h.pc
  have q := g.context.access (j := j) g.pc
  cases right : (scalarAt j).right with
  | some b =>
    have l := (h.context.leaf p h.state right).path
    have k := (g.context.leaf q g.state right).path
    refine ⟨_,leafOut j t,_,.leaf l,?_⟩
    rw [l.public k stack pool]
    exact .leaf k
  | none =>
    have eq := power_site right
    subst j
    obtain ⟨u,l⟩ := (h.context.power p h.state).path
    obtain ⟨z,k⟩ := (g.context.power q g.state).path
    refine ⟨u,z,_,.power l,?_⟩
    rw [l.start.paired k.start stack pool]
    exact .power k

end Crypto.Secp256k1.Verify.RISCV64
