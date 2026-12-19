import Proofs.Secp256k1Verify.ARMScalarContext
import Proofs.Secp256k1Verify.ScalarOrder

namespace Crypto.Secp256k1.Verify.ARM64
open Sign (order)
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] scalarEntry scalarSetup scalarEvents leafOut leafTrace PowerStart.trace
attribute [local irreducible] scalarStep initialCells

structure ScalarCursor (base : BitVec 64) (n : Nat) (s : State) (v : Cell → Nat) : Prop where
  context : ScalarContext base (s.sp) (s.readReg64 .x26) s
  pc : s.pc = base + BitVec.ofNat 64 (scalarPC n)
  live : s.status = .Running
  state : ScalarState s.mem (s.sp) n v

inductive ScalarPath (base : BitVec 64)  :
    Fin 8 → State → (Cell → Nat) → List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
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
  refine ⟨?_,out.pc,out.live,?_⟩
  · rw [out.stack,out.pool]
    exact h.context.transfer out.update.outside out.window
  · rw [out.stack]
    exact out.state

theorem ScalarCursor.paired (h : ScalarCursor base j.val s v) (g : ScalarCursor base j.val t w)
    (stack : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    ∃ u z events, ScalarPath base j s v events u ∧ ScalarPath base j t w events z := by
  have p := h.context.access (j := j) h.live h.pc
  have q := g.context.access (j := j) g.live g.pc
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

end Crypto.Secp256k1.Verify.ARM64
