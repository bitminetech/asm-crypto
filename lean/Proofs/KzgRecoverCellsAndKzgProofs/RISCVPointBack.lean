import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPointFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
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
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

def head (p : Stage) (c : Context) (i : Nat) :=
  if i < 8192 then c.base + BitVec.ofNat 64 (Products.offset p)
  else c.base + BitVec.ofNat 64 (Spectral.offset p.next)

structure Head (p : Stage) (c : Context) (l : Layout) (v : Input) (u : CPU)
    (ys : List CosetEvals) (i : Nat) (s : CPU) : Prop extends StateAt p l v u ys i s where
  pc : s.pc = head p c i

structure Access (p : Stage) (c : Context) (b : Block) (s : CPU) : Prop where
  image : Installed c s
  grant : Grants c p b s

structure Back (p : Stage) (c : Context) (s : CPU) : Prop extends Access p c .next s where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset p .next)

theorem Access.path {b : Block} (h : Access p c b s)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset p b)) :
    Path c s (events p b s) (move p b s) :=
  replay (c := c) p b s pc h.image h.grant

attribute [local irreducible] move

theorem Back.next (a : Back p c s) (h : Advanced p l v u ys i s) (hi : i < 8192) :
    Head p c l v u ys (i+1) (move p .next s) := by
  obtain ⟨k,mem,idx,pc⟩ := advance_effect p s
  have inc : s.reg 27 + 1 = BitVec.ofNat 64 (i+1) := by
    change index s + 1 = _
    rw [h.iter,BitVec.ofNat_add];rfl
  have nat : (BitVec.ofNat 64 (i+1)).toNat = i+1 :=
    Nat.mod_eq_of_lt (by change _ < 18446744073709551616;omega)
  refine ⟨?_,?_⟩
  · refine ⟨unchanged h.toCore mem k.1 h.live,h.ptr.next k,idx.trans inc,?_⟩
    rw [mem]
    exact h.buffers
  · rw [pc,inc,nat,a.pc,head]
    split <;> cases p <;> rw [BitVec.add_assoc] <;> rfl

theorem Back.paired (a : Back p c s) (b : Back p c t) (_h : Advanced p l v u ys i s)
    (_g : Advanced p l v w ys i t) (_top : (stack u).body = (stack w).body) :
    events p .next s = events p .next t :=
  advance_trace p s t (a.pc.trans b.pc.symm)

#print axioms Access.path
#print axioms Back.next
#print axioms Back.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
