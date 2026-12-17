import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.X86Steps
import Proofs.KzgG1Lincomb.X86Enter
import Proofs.KzgG1Lincomb.X86Read


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}


namespace Family
variable (a : Family w) (z : w.Shared)
include z


omit z in
def bodyCost (a : Family w) : Nat := Loop.budget w.req.n * (a.cost+256) + 1

theorem body (permit : w.Permission) (svc : a.Callees)
    (h : ∀ b, w.Here b (S b) 63)
    (scalar : ∀ b, (S b).regs.get .rsi = w.req.scalars) :
    ∃ T, a.Travel S T a.bodyCost ∧ ∀ b, w.Here b (T b) 627 ∧
      (T b).regs.get .rax = 0#64 ∧ w.req.Result (view (w.entry b)) (view (T b)) 0#64 := by
  have start : a.model.holds S .start := fun b => ⟨h b,scalar b,empty _⟩
  obtain ⟨U,⟨e,path,le⟩,done,val⟩ := Loop.execute (a.prepare z permit svc) (a.steps z permit svc) start
  have bound : a.Travel S U (Loop.budget w.req.n * (a.cost+256)) := ⟨e,path,le⟩
  obtain ⟨T,r,t⟩ := a.doSuccess z (S := U) (fun b => (done b).toHere)
  refine ⟨T,bound.join r,?_⟩
  intro b
  refine ⟨(t b).toHere,(t b).ans,Request.success w.layout.large ?_⟩
  rw [z.same b]
  unfold view
  rw [(t b).memory]
  exact val b

#print axioms body

end Family
end Session
end Crypto.Kzg.G1Lincomb.X86_64
