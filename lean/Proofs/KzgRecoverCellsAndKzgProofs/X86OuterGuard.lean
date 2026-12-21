import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterFixed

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

structure Test (c : Context) (s : Cpu) : Prop extends Access c .test s where
  pc : s.rip = c.base + 482#64
  target : canonical (c.base + 781#64) = true

structure Tested (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (t : Cpu) : Prop extends Head l v u ys i t where
  key : t.regs.get .rax = BitVec.ofNat 64 i
  pc : t.rip = c.base + (if i < (absent v).size then 498#64 else 781#64)

theorem Test.result (a : Test c s) (h : Head l v u ys i s) (lt : i ≤ (absent v).size) :
    Tested c l v u ys i (run .test s) := by
  have size := Short.absent_size h.data.table.room.ready
  have hi : i < 2^64 := by omega
  have bound : (absent v).size < 2^64 := by omega
  have target : canonical (s.rip + 299#64) = true := by rw [a.pc,BitVec.add_assoc];exact a.target
  have ix : Control.index s = BitVec.ofNat 64 i := h.iter
  have n : Control.count s = BitVec.ofNat 64 (absent v).size := h.length
  have keep : Same s (run .test s) := by
    rw [run,Control.branch s h.live target]
    constructor <;> simp (config := {decide := true}) [main,bank,Regs.get_set_ne]
  have m : (run .test s).mem = s.mem := by rw [run,Control.branch s h.live target]
  refine ⟨⟨h.toAt.move keep m,by rw [m];exact h.digits⟩,?_,?_⟩
  · rw [run,Control.branch s h.live target]
    exact (Regs.get_set_same s.regs .rax _).trans ix
  · simp only [run,Control.branch s h.live target,n,ix,a.pc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,
      Nat.mod_eq_of_lt bound,BitVec.add_assoc]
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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
