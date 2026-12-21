import Proofs.KzgRecoverCellsAndKzgProofs.ARMDescendControl

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Descending
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Path Installed)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)

open FactorCall (Current Scaled Bound Keep)
open Short (Partial Holds)
open Factor (product)

variable {l : Layout} {v : Input} {c : Context} {s t u w r z : State} {xs log tr : Log}
  {i : Nat} {x : Fr} {p : Array Fr}

def move (b : Block) (s : State) := runDecoded (code b) s
def blockLog (b : Block) (s : State) := decodedEvents (code b) s

structure Gate (c : Context) (b : Block) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset b)
  image : Installed c s
  grants : Grants c b s

variable {b : Block}

theorem Gate.path (h : Gate c b s) : Path c s (blockLog b s) (move b s) :=
  replay b s h.pc h.image h.grants

theorem Gate.pair (h : Gate c b s) (g : Gate c b t) (f : Bound l v u s i)
    (k : Bound l v w t i) (st : (stack u).body = (stack w).body) :
    ∃ xs : Log, Path c s xs (move b s) ∧ Path c t xs (move b t) ∧ xs.length ≤ 2 := by
  have eq := Control.same_trace s t (h.pc.trans g.pc.symm) (f.same k st).stack (f.index.trans k.index.symm)
  have e : blockLog b s = blockLog b t := by cases b;exact eq.1;exact eq.2
  refine ⟨_,h.path,e.symm ▸ g.path,?_⟩
  cases b <;> exact of_decide_eq_true rfl

theorem Gate.test (h : Gate c .test s) (f : Bound l v u s i) (lim : i ≤ 64) :
    let t := move .test s
    t.pc = c.base + (if i = 0 then 608#64 else 560#64) ∧ Keep s t ∧ t.mem = s.mem := by
  have zero : BitVec.ofNat 64 i = 0 ↔ i = 0 := by
    constructor
    · intro he
      have e := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at e
      exact e
    · rintro rfl; rfl
  simp only [move,Control.branch,f.index,zero,h.pc,BitVec.add_assoc]
  split <;> exact ⟨rfl,by unfold Keep;exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem Gate.enter (h : Gate c .test s) (f : Current l v u p x i s) :
    Current l v u p x i (move .test s) ∧
    (move .test s).pc = c.base + (if i = 0 then 608#64 else 560#64) := by
  obtain ⟨pc,k,m⟩ := h.test f.toBound (f.index_lt.le.trans f.size)
  have impact : Impact l v (stack u) .short s.mem (move .test s).mem := by
    rw [m]
    exact ⟨fun _ _ _ _ => rfl⟩
  exact ⟨⟨f.toBound.keep k impact,f.size,f.index_lt,by rw [m];exact f.factor,
    by rw [m];exact f.digits⟩,pc⟩

#print axioms Gate.path
#print axioms Gate.pair
#print axioms Gate.test
#print axioms Gate.enter
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Descending
