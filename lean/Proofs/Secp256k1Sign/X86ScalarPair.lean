import Proofs.Secp256k1Sign.X86ScalarContext
import Proofs.Secp256k1Sign.ScalarOrder

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] scalarEntry scalarSetup scalarEvents leafOut leafTrace PowerStart.trace
attribute [local irreducible] scalarStep initialCells

structure ScalarCursor (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (n : Nat) (s : Cpu) (v : Cell → Nat) : Prop where
  context : ScalarContext os base a (s.regs.get .rsp) (s.regs.get .r15) s
  pc : s.rip = base + BitVec.ofNat 64 (scalarPC n)
  live : s.ms = none
  state : ScalarState (byteView s.mem) (s.regs.get .rsp) n v

inductive ScalarPath (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority)  :
    Fin 9 → Cpu → (Cell → Nat) → List Crypto.X86_64.Event → Cpu → Prop where
  | leaf {j s v b} (run : LeafPath os base a j s v b) :
      ScalarPath os base a j s v (leafTrace os j s) (leafOut os j s)
  | power {s v t} (run : PowerPath os base a s v t) :
      ScalarPath os base a 6 s v run.start.trace t

variable {os base a other s t v w events} {j : Fin 9}

theorem ScalarPath.result (p : ScalarPath os base a j s v events t) : ScalarResult base j s t v := by
  cases p with
  | leaf run => exact run.result
  | power run => exact run.result

theorem ScalarCursor.advance (h : ScalarCursor os base a j.val s v) (p : ScalarPath os base a j s v events t) :
    ScalarCursor os base a (j.val+1) t (scalarStep v j) := by
  have out := p.result
  refine ⟨?_,out.pc,out.live,?_⟩
  · rw [out.stack,out.pool]
    exact h.context.transfer out.update.outside
  · rw [out.stack]
    exact out.state

theorem ScalarCursor.paired (h : ScalarCursor os base a j.val s v) (g : ScalarCursor os base other j.val t w)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    ∃ u z events, ScalarPath os base a j s v events u ∧ ScalarPath os base other j t w events z := by
  have p := h.context.access (j := j) h.live h.pc
  have q := g.context.access (j := j) g.live g.pc
  cases right : (scalarAt j).right with
  | some b =>
    have l := (h.context.leaf p h.state right).path
    have k := (g.context.leaf q g.state right).path
    refine ⟨_,leafOut os j t,_,.leaf l,?_⟩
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

end Crypto.Secp256k1.Sign.X86_64
