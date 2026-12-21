import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterFixed

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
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

structure Test (c : Context) (s : CPU) : Prop extends Access c .test s where
  pc : s.pc = c.base + 424#64


structure Tested (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (i : Nat) (t : CPU) : Prop extends Head l v u ys i t where
  key : t.reg 17 = BitVec.ofNat 64 i
  pc : t.pc = c.base + (if i < (absent v).size then 430#64 else 656#64)

theorem Test.result (a : Test c s) (h : Head l v u ys i s) (lt : i ≤ (absent v).size) :
    Tested c l v u ys i (run .test s) := by
  have size := Short.absent_size h.data.table.room.ready
  have hi : i < 2^64 := by omega
  have bound : (absent v).size < 2^64 := by omega
  obtain ⟨k,m,key,pc⟩ := Control.branch s
  have eq := h.toAt.move (fixed k) m
  refine ⟨⟨eq,by rw [m];exact h.digits⟩,key.trans h.iter,?_⟩
  rw [pc,h.length,h.iter,a.pc,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt bound,
    BitVec.add_assoc]
  split <;> rfl

theorem Test.paired (a : Test c s) (b : Test c t) (h : Head l v u ys i s)
    (k : Head l v w ys i t) (lt : i ≤ (absent v).size) (sp : (stack u).body = (stack w).body) :
    ∃ xs : Log, Path c s xs (run .test s) ∧ Path c t xs (run .test t) ∧ xs.length ≤ 8 ∧
      Tested c l v u ys i (run .test s) ∧ Tested c l v w ys i (run .test t) := by
  have left := a.result h lt
  have right := b.result k lt
  have eq := test_trace h.toAt k.toAt (a.pc.trans b.pc.symm) (h.sp.trans (sp.trans k.sp.symm))
  exact ⟨_,a.path a.pc,eq.symm ▸ b.path b.pc,length _ _,left,right⟩

#print axioms Test.result
#print axioms Test.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
