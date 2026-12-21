import Proofs.KzgVerifyCellKzgProofBatch.InterpolationWords
import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateInit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

structure Tick (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : State) (i j : Nat) (sum coeff : Array Fr) (s : State) : Prop where
  pc : s.pc = c.base + 1168#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  pointer : s.mem.read64 ((stack u).body + 104#64) = (CellRow.make l v i).poly.base
  counters : s.readReg64 .x27 = BitVec.ofNat 64 i ∧ s.readReg64 .x28 = (Accumulator.area l v).base
  number : s.readReg64 .x13 = BitVec.ofNat 64 j
  live : s.status = .Running
  data : Accumulator.Work l v y es i j sum coeff s.mem

attribute [local irreducible] init

theorem Complete.init_path (h : Complete c l v p y es u i s) (image : Installed c s) :
    Path c s (decodedEvents (code .init) s) (init s) := by
  have live := (init_effect s).1.2.2.2.2.2.2.2.2.2.trans h.live
  unfold init at live ⊢
  exact replay .init s h.pc image live

theorem Complete.start (h : Complete c l v p y es u i s) (image : Installed c s) :
    ∃ sum coeff, Tick c l v p y es u i 0 sum coeff (init s) := by
  have path := h.init_path image
  obtain ⟨a,b,data⟩ := h.data
  obtain ⟨keep,mem,pos,zero,idx,base⟩ := init_effect s
  have bank := h.bank.move keep (fun _ _ => by rw [mem])
  refine ⟨a,b,?_,Blocks.keep path image,bank,?_,⟨idx.trans h.counters.1,base.trans h.counters.2⟩,
    zero,keep.2.2.2.2.2.2.2.2.2.trans h.live,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · rw [mem,h.pointer]
  · rw [mem]; exact data.start

theorem Complete.paired (h : Complete c l v p y es u i s) (z : Complete c l v p y es w i t)
    (same : stack u = stack w) (left : Installed c s) (right : Installed c t) :
    ∃ log : Events, Path c s log (init s) ∧ Path c t log (init t) ∧ log.length = 1 := by
  have eq := init_trace s t (h.pc.trans z.pc.symm)
    (h.bank.sp.trans ((congrArg Stack.body same).trans z.bank.sp.symm))
  exact ⟨_,h.init_path left,eq.symm ▸ z.init_path right,rfl⟩

#print axioms Complete.init_path
#print axioms Complete.start
#print axioms Complete.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
