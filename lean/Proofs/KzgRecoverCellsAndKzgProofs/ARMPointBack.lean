import Proofs.KzgRecoverCellsAndKzgProofs.ARMPointFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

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

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

def head (p : Stage) (c : Context) (i : Nat) :=
  if i < 8192 then c.base + BitVec.ofNat 64 (Products.offset p)
  else c.base + BitVec.ofNat 64 (Spectral.offset p.next)

structure Head (p : Stage) (c : Context) (l : Layout) (v : Input) (u : State)
    (ys : List CosetEvals) (i : Nat) (s : State) : Prop extends StateAt p l v u ys i s where
  pc : s.pc = head p c i

structure Access (p : Stage) (c : Context) (b : Block) (s : State) : Prop where
  image : Installed c s
  grant : Grants c p b s

structure Back (p : Stage) (c : Context) (s : State) : Prop extends Access p c .next s where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset p .next)

theorem Access.path {b : Block} (h : Access p c b s)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset p b)) :
    Path c s (events p b s) (move p b s) :=
  replay (c := c) p b s pc h.image h.grant

attribute [local irreducible] move

theorem Back.next (a : Back p c s) (h : Advanced p l v u ys i s) (hi : i < 8192) :
    Head p c l v u ys (i+1) (move p .next s) := by
  obtain ⟨k,mem,idx,pc⟩ := advance_effect p s
  have inc : s.readReg64 .x25 + 1 = BitVec.ofNat 64 (i+1) := by
    change index s + 1 = _
    rw [h.iter,BitVec.ofNat_add];rfl
  have nat : (BitVec.ofNat 64 (i+1)).toNat = i+1 :=
    Nat.mod_eq_of_lt (by change _ < 18446744073709551616;omega)
  refine ⟨?_,?_⟩
  · refine ⟨unchanged h.toCore mem k.1 (k.2.2.2.2.trans h.live),h.ptr.next k,idx.trans inc,?_⟩
    rw [mem]
    exact h.buffers
  · rw [pc,inc,nat,a.pc,head]
    split <;> cases p <;> rw [BitVec.add_assoc] <;> rfl

theorem Back.paired (a : Back p c s) (b : Back p c t) (h : Advanced p l v u ys i s)
    (g : Advanced p l v w ys i t) (top : (stack u).body = (stack w).body) :
    events p .next s = events p .next t :=
  advance_trace p s t (a.pc.trans b.pc.symm)
    (h.sp.trans (top.trans g.sp.symm)) (h.iter.trans g.iter.symm)

#print axioms Access.path
#print axioms Back.next
#print axioms Back.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
