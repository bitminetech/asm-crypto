import Proofs.KzgRecoverCellsAndKzgProofs.X86SpectralInput

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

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
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Transforms (Step Matches input output)
open Arena (VectorAt)
open Duplicate (Core)
open Crypto.Kzg.Fft (Request)
open Crypto.Kzg.Fft.X86_64 (layoutAt request SameCaller instructionBound Caller)
variable {b : Step}

attribute [local irreducible] args launch

structure Plain (b : Step) (c : Context) (s : Cpu) where
  ready : Ready c b s
  plain : b.coset = false
  callee : Caller (target c b)
  machine : callee.ctx.entry = launch c b s
  degree : callee.ctx.k = 13
  mode : callee.ctx.inverse = b.inv
  feature : callee.ctx.adx = c.adx

theorem Plain.request_eq (a : Plain b c s) (d : Data b l v u ys s) :
    request a.callee.ctx.entry a.callee.ctx.k a.callee.ctx.inverse = spec c l v b := by
  rw [a.machine,a.degree,a.mode]
  exact a.ready.specification d

theorem Plain.same {zs : List CosetEvals} (a : Plain b c s) (e : Plain b c t)
    (d : Data b l v u ys s) (f : Data b l v r zs t) (top : s.regs.get .rsp = t.regs.get .rsp) :
    SameCaller a.callee e.callee := by
  refine ⟨a.callee.pc.trans e.callee.pc.symm,?_,(a.request_eq d).trans (e.request_eq f).symm,a.feature.trans e.feature.symm⟩
  · change layoutAt a.callee.ctx.entry = layoutAt e.callee.ctx.entry
    rw [a.machine,e.machine]
    unfold layoutAt
    rw [a.ready.fields.1,e.ready.fields.1,top]

structure Pass {b : Step} {c : Context} {s : Cpu} (a : Plain b c s) (xs log : Log) (t : Cpu) : Prop where
  setup : Path c s xs (launch c b s)
  count : xs.length ≤ 9
  execution : Fourier.Run a.callee log t
  cost : log.length ≤ instructionBound 13

theorem Plain.pair {zs : List CosetEvals} (a : Plain b c s) (e : Plain b c t)
    (d : Data b l v u ys s) (f : Data b l v r zs t) (top : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ xs log w z, Pass a xs log w ∧ Pass e xs log z := by
  obtain ⟨xs,p,q,n⟩ := a.ready.paired e.ready top
  obtain ⟨log,w,z,h,g,lim⟩ := Fourier.pair a.callee e.callee (a.same e d f top)
  rw [a.degree] at lim
  exact ⟨_,_,_,_,⟨p,n,h,lim⟩,⟨q,n,g,lim⟩⟩

#print axioms Plain.request_eq
#print axioms Plain.same
#print axioms Plain.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
