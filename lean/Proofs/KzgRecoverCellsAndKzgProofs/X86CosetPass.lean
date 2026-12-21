import Proofs.KzgRecoverCellsAndKzgProofs.X86CosetCall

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
open Crypto.Kzg.CosetFft.X86_64 (Call PublicCall degree backward Profile)
local notation "cosetArgs" => Crypto.Kzg.CosetFft.X86_64.args
variable {b : Step}

attribute [local irreducible] args launch

open Crypto.HMACSHA256 (stackRegion)

variable {a : Twisted b c s}

theorem Turn.back (h : Turn a xs log t) :
    t.rip = resume c b ∧ Keep b s t := by
  have back := h.execution.back
  rw [a.machine] at back
  exact a.ready.returned back

theorem Turn.frame (h : Turn a xs log t) (d : Data b l v u ys s) :
    Impact l v (stack u) b.buffer (byteView s.mem) (byteView t.mem) := by
  have frame : Crypto.Kzg.CosetFft.X86_64.frame a.callee.cpu = stackRegion (stack u).child 272 := by
    rw [a.machine]
    change stackRegion ((launch c b s).regs.get .rsp) 272 = _
    rw [a.ready.fields.1,d.sp]
    rfl
  have result := h.execution.frame
  have ptr := (a.request_eq d)
  unfold Crypto.Kzg.CosetFft.X86_64.poly at result
  rw [ptr,(matches_spec c l v b).values,frame,a.machine] at result
  constructor
  intro q free link miss
  exact (result q (free 272 (by change _ ≤ 2352; decide)) miss).trans (a.ready.link d.toCore q link)

theorem Turn.values (h : Turn a xs log t) (d : Data b l v u ys s) :
    VectorAt l v b.buffer (byteView t.mem) (Transforms.output v ys.toArray b) := by
  obtain ⟨val,roots⟩ := a.ready.before d
  apply (matches_spec c l v b).transform val roots
  have out := h.execution.output
  unfold Crypto.Kzg.CosetFft.X86_64.poly at out
  rw [a.request_eq d,a.machine] at out
  simp only [Transforms.answer,a.coset,if_true]
  exact out

theorem Turn.core (h : Turn a xs log t) (d : Data b l v u ys s) : Core l v u ys t := by
  obtain ⟨eq,live⟩ := h.back.2.main d.toCore
  exact d.toCore.update eq live (h.frame d) (by cases b <;> intro p <;> cases p)

#print axioms Turn.back
#print axioms Turn.frame
#print axioms Turn.values
#print axioms Turn.core
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
