import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSpectralBack
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFourierRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Transforms (Step Matches input output)
open Arena (VectorAt)
open Duplicate (Core)
open Crypto.Kzg.Fft (Request)
open Crypto.Kzg.Fft.RISCV64 (layoutAt request SameCaller instructionBound Call)
variable {b : Step}

attribute [local irreducible] args launch

def spec (c : Context) (l : Layout) (v : Input) (b : Step) : Request :=
  ⟨(area l v b.buffer).base,order c,(area l v .roots).base,direction c b,13,b.inv⟩

theorem matches_spec (c : Context) (l : Layout) (v : Input) (b : Step) :
    Matches b l v (spec c l v b) := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

structure Data (b : Step) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) (s : CPU) : Prop
    extends Core l v u ys s where
  vals : values b s = (area l v b.buffer).base
  roots : table b s = (area l v .roots).base
  dataIn : VectorAt l v b.buffer s.mem (input v ys.toArray b)

theorem Ready.specification (r : Ready c b s) (d : Data b l v u ys s) :
    request (launch c b s) 13 b.inv = spec c l v b := by
  obtain ⟨_,a,n,p,q,_⟩ := r.fields
  unfold request
  erw [a,n,p,q,d.vals,d.roots]
  rfl

theorem Keep.main (h : Keep b s t) (a : Core l v u ys s) :
    Factors.main t = Factors.main s ∧ True := by
  obtain ⟨top,r0,_,_,r3,r4,r5,_,_,_,last⟩ := h
  exact ⟨by simp only [Factors.main,bank,top,r0,r3,r4,r5,last],a.live⟩

#print axioms matches_spec
#print axioms Ready.specification
#print axioms Keep.main
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
