import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCosetRun
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSpectralPass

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
open Crypto.Kzg.CosetFft.RISCV64 (Call PublicCall degree backward)
local notation "cosetArgs" => Crypto.Kzg.CosetFft.RISCV64.args
variable {b : Step}

attribute [local irreducible] args launch


structure Twisted (b : Step) (c : Context) (s : CPU) where
  ready : Ready c b s
  coset : b.coset = true
  callee : Call (target c b)
  machine : callee.cpu = launch c b s
  degreeEq : degree callee.cpu = 13
  mode : backward callee.cpu = b.inv
  ambient : Crypto.Kzg.CosetFft.RISCV64.Environment (target c b) callee.cpu
  held : ∀ p, Crypto.Kzg.ComputeCells.RISCV64.Holds ambient.schedule p

theorem Twisted.request_eq (j : Twisted b c s) (d : Data b l v u ys s) :
    cosetArgs j.callee.cpu = spec c l v b := by
  unfold Crypto.Kzg.CosetFft.RISCV64.args
  rw [j.degreeEq,j.mode,j.machine]
  exact j.ready.specification d

theorem Twisted.same {zs : List CosetEvals} (a : Twisted b c s) (e : Twisted b c t)
    (d : Data b l v u ys s) (f : Data b l v r zs t) (top : s.reg 2 = t.reg 2) :
    PublicCall a.callee e.callee := by
  refine ⟨?_,(a.request_eq d).trans (e.request_eq f).symm,?_⟩
  · rw [a.machine,e.machine]
    erw [a.ready.fields.1,e.ready.fields.1,top]
  · rw [a.machine,e.machine]
    exact a.ready.fields.2.2.2.2.2.1.trans e.ready.fields.2.2.2.2.2.1.symm

structure Turn {b : Step} {c : Context} {s : CPU} (a : Twisted b c s) (xs log : Log) (t : CPU) : Prop where
  setup : Path c s xs (launch c b s)
  count : xs.length ≤ 9
  execution : Cosets.Run a.callee log t
  cost : log.length ≤ Cosets.cost

theorem Twisted.pair {zs : List CosetEvals} (a : Twisted b c s) (e : Twisted b c t)
    (d : Data b l v u ys s) (f : Data b l v r zs t) (top : s.reg 2 = t.reg 2) :
    ∃ xs log w z, Turn a xs log w ∧ Turn e xs log z := by
  obtain ⟨xs,p,q,n⟩ := a.ready.paired e.ready
  obtain ⟨log,w,z,h,g⟩ := Cosets.pair (a.same e d f top) a.ambient e.ambient a.held e.held
  have size : (cosetArgs a.callee.cpu).n = 8192 := by rw [a.request_eq d];rfl
  have lim := Cosets.limit h size a.degreeEq
  exact ⟨_,_,_,_,⟨p,n,h,lim⟩,⟨q,n,g,lim⟩⟩

#print axioms Twisted.request_eq
#print axioms Twisted.same
#print axioms Twisted.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
