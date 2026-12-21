import Proofs.KzgVerifyCellKzgProofBatch.InterpolationWords
import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateInit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

structure Tick (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : CPU) (i j : Nat) (sum coeff : Array Fr) (s : CPU) : Prop where
  pc : s.pc = c.base + 912#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  pointer : s.mem.read64 ((stack u).body + 104#64) = (CellRow.make l v i).poly.base
  counters : s.reg 25 = BitVec.ofNat 64 i ∧ s.reg 26 = (Accumulator.area l v).base
  number : s.reg 27 = BitVec.ofNat 64 j
  data : Accumulator.Work l v y es i j sum coeff s.mem

attribute [local irreducible] init

theorem Complete.init_path (h : Complete c l v p y es u i s) (image : Installed c s)
    (g : Grants c .init s) :
    Path c s (observations (code .init) s) (init s) := by
  unfold init
  exact replay .init s h.pc image g

theorem Complete.start (h : Complete c l v p y es u i s) (image : Installed c s)
    (g : Grants c .init s) :
    ∃ sum coeff, Tick c l v p y es u i 0 sum coeff (init s) := by
  have path := h.init_path image g
  obtain ⟨a,b,data⟩ := h.data
  obtain ⟨keep,mem,pos,zero,idx,base⟩ := init_effect s
  have bank := h.bank.move keep (fun _ _ => by rw [mem])
  refine ⟨a,b,?_,Blocks.keep path image,bank,?_,⟨idx.trans h.counters.1,base.trans h.counters.2⟩,
    zero,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [mem,h.pointer]
  · rw [mem]; exact data.start

theorem Complete.paired (h : Complete c l v p y es u i s) (z : Complete c l v p y es w i t)
    (left : Installed c s) (right : Installed c t)
    (a : Grants c .init s) (b : Grants c .init t) :
    ∃ log : Events, Path c s log (init s) ∧ Path c t log (init t) ∧ log.length = 1 := by
  have eq := init_trace s t (h.pc.trans z.pc.symm)
  exact ⟨_,h.init_path left a,eq.symm ▸ z.init_path right b,rfl⟩

#print axioms Complete.init_path
#print axioms Complete.start
#print axioms Complete.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
