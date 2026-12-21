import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSpectralInput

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

structure Plain (b : Step) (c : Context) (s : CPU) where
  ready : Ready c b s
  plain : b.coset = false
  callee : Call (target c b)
  machine : callee.cpu = launch c b s
  degree : callee.k = 13
  mode : callee.inverse = b.inv

theorem Plain.request_eq (a : Plain b c s) (d : Data b l v u ys s) :
    request a.callee.cpu a.callee.k a.callee.inverse = spec c l v b := by
  rw [a.machine,a.degree,a.mode]
  exact a.ready.specification d

theorem Plain.same {zs : List CosetEvals} (a : Plain b c s) (e : Plain b c t)
    (d : Data b l v u ys s) (f : Data b l v r zs t) (top : s.reg 2 = t.reg 2) :
    SameCaller a.callee e.callee := by
  refine ⟨a.callee.entry.trans e.callee.entry.symm,?_,(a.request_eq d).trans (e.request_eq f).symm⟩
  · change layoutAt a.callee.cpu = layoutAt e.callee.cpu
    rw [a.machine,e.machine]
    unfold layoutAt
    erw [a.ready.fields.1,e.ready.fields.1,top]

structure Pass {b : Step} {c : Context} {s : CPU} (a : Plain b c s) (xs log : Log) (t : CPU) : Prop where
  setup : Path c s xs (launch c b s)
  count : xs.length ≤ 9
  execution : Fourier.Run a.callee log t
  cost : log.length ≤ instructionBound 13

theorem Plain.pair {zs : List CosetEvals} (a : Plain b c s) (e : Plain b c t)
    (d : Data b l v u ys s) (f : Data b l v r zs t) (top : s.reg 2 = t.reg 2) :
    ∃ xs log w z, Pass a xs log w ∧ Pass e xs log z := by
  obtain ⟨xs,p,q,n⟩ := a.ready.paired e.ready
  obtain ⟨log,w,z,h,g,lim⟩ := Fourier.pair a.callee e.callee (a.same e d f top)
  rw [a.degree] at lim
  exact ⟨_,_,_,_,⟨p,n,h,lim⟩,⟨q,n,g,lim⟩⟩

#print axioms Plain.request_eq
#print axioms Plain.same
#print axioms Plain.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
