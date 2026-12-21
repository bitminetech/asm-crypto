import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterControl

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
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


structure Access (c : Context) (b : Block) (s : Cpu) : Prop where
  image : Installed c s
  grants : Grants c b s

theorem Access.path {b : Block} (h : Access c b s)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b)) : Path c s (events b s) (run b s) :=
  replay b s pc h.image h.grants

theorem length (b : Block) (s : Cpu) : (events b s).length ≤ 8 := by
  cases b <;> exact of_decide_eq_true rfl

theorem test_trace (h : At l v u ys i s) (k : At l v w ys i t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    events .test s = events .test t := by
  exact (Control.same_trace s t h.live k.live pc sp).1

theorem advance_trace (h : At l v u ys i s) (k : At l v w ys i t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    events .advance s = events .advance t := by
  exact (Control.same_trace s t h.live k.live pc sp).2

#print axioms Access.path
#print axioms length
#print axioms test_trace
#print axioms advance_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
