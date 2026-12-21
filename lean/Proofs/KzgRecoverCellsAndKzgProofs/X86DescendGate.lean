import Proofs.KzgRecoverCellsAndKzgProofs.X86DescendControl

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Path Installed)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)
open Crypto.X86_64 (byteView)

open FactorCall (Current Scaled Bound Keep)
open Short (Partial Holds)
open Factor (product)

variable {l : Layout} {v : Input} {c : Context} {s t u w r z : Cpu} {xs log tr : Log}
  {i : Nat} {x : Fr} {p : Array Fr}

def move (b : Block) (s : Cpu) := execute (code b) s
def blockLog (b : Block) (s : Cpu) := rangeEvents (code b) s

structure Gate (c : Context) (b : Block) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset b)
  image : Installed c s
  grants : Grants c b s
  live : s.ms = none
  target : canonical (c.base + (match b with | .test => 729#64 | .back => 644#64)) = true

variable {b : Block}

theorem Gate.path (h : Gate c b s) : Path c s (blockLog b s) (move b s) :=
  replay b s h.pc h.image h.grants

theorem Gate.pair (h : Gate c b s) (g : Gate c b t) (f : Bound l v u s i)
    (k : Bound l v w t i) (st : (stack u).body = (stack w).body) :
    ∃ xs : Log, Path c s xs (move b s) ∧ Path c t xs (move b t) ∧ xs.length ≤ 2 := by
  have eq := Control.same_trace s t h.live g.live (h.pc.trans g.pc.symm) (f.same k st).stack
  have e : blockLog b s = blockLog b t := by cases b;exact eq.1;exact eq.2
  refine ⟨_,h.path,e.symm ▸ g.path,?_⟩
  cases b <;> exact of_decide_eq_true rfl

theorem Gate.test (h : Gate c .test s) (f : Bound l v u s i) (lim : i ≤ 64) :
    let t := move .test s
    t.rip = c.base + (if i = 0 then 729#64 else 652#64) ∧ Keep s t ∧ t.mem = s.mem := by
  have zero : BitVec.ofNat 64 i = 0 ↔ i = 0 := by
    constructor
    · intro he
      have e := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at e
      exact e
    · rintro rfl; rfl
  have ok : canonical (s.rip + 85#64) = true := by rw [h.pc,BitVec.add_assoc];exact h.target
  have ix : Control.index s = BitVec.ofNat 64 i := f.index
  simp only [move,Control.branch _ h.live ok,ix,zero,h.pc,BitVec.add_assoc]
  split <;> exact ⟨rfl,by unfold Keep;exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,trivial⟩

theorem Gate.enter (h : Gate c .test s) (f : Current l v u p x i s) :
    Current l v u p x i (move .test s) ∧
    (move .test s).rip = c.base + (if i = 0 then 729#64 else 652#64) := by
  obtain ⟨pc,k,m⟩ := h.test f.toBound (f.index_lt.le.trans f.size)
  have impact : Impact l v (stack u) .short (byteView s.mem) (byteView (move .test s).mem) := by
    rw [m]
    exact ⟨fun _ _ _ _ => rfl⟩
  exact ⟨⟨f.toBound.keep k impact,f.size,f.index_lt,by rw [m];exact f.factor,
    by rw [m];exact f.digits⟩,pc⟩

#print axioms Gate.path
#print axioms Gate.pair
#print axioms Gate.test
#print axioms Gate.enter
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
