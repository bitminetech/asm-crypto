import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerControl

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell base location free)
open VerifyBlobKzgProofBatch.Weights (Literal)
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)
open Crypto.BlsXmd.RISCV64 (li ins lift)
open VerifyBlobKzgProofBatch.RISCV64.Seed (copies tick advance written)
open Crypto.BlsG1Neg (copied_words_memory)

open Table (Prefix Slots Room)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (inside)

open Crypto.Poly1305.RISCV64 (observations)

structure Cursor (c : Context) (l : Layout) (v : Input) (k : Stack) (p : Prefix)
    (x : Fr) (i : Nat) (s : CPU) : Prop where
  pc : s.pc = c.base + 574#64
  image : Installed c s
  bank : Bank l v k p s
  data : Progress l v x i s.mem
  pos : 0 < i
  idx : (s.reg 25).toNat = i
  dest : s.reg 26 = (cell l v 0).base

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : CPU} {x : Fr} {p : Prefix} {i : Nat}

theorem Seed.start (h : Seed c l v k s) (b : Bank l v k p s) (start : Progress l v x 0 s.mem) :
    Cursor c l v k p x 1 (seeded s) := by
  refine ⟨h.effect.2.1,Blocks.keep h.run h.image,h.bank b,h.progress start,by decide,
    ?_,h.effect.2.2.1⟩
  rw [h.effect.2.2.2.1];rfl

def tested (s : CPU) := execute (code .test) s

theorem Cursor.effect (h : Cursor c l v k p x i s) :
    Arrays.Keep s (tested s) ∧ (tested s).mem = s.mem ∧
    (tested s).pc = c.base + (if i < v.commitments.size then 578#64 else 604#64) ∧
    (tested s).reg 25 = s.reg 25 ∧ (tested s).reg 26 = s.reg 26 := by
  rw [tested,Control.branch,h.idx,h.bank.count,h.pc]
  split <;> simp only [Arrays.Keep,CPU.reg,BitVec.add_assoc,and_self,true_and,and_true] <;> rfl

theorem Cursor.path (h : Cursor c l v k p x i s) :
    Path c s (observations (code .test) s) (tested s) := by
  exact replay (c := c) .test s h.pc h.image ⟨rfl,trivial⟩

theorem Cursor.pair (h : Cursor c l v k p x i s) (g : Cursor c l v k p x i t) :
    ∃ log, Path c s log (tested s) ∧ Path c t log (tested t) ∧ log.length = 1 := by
  have pc := h.pc.trans g.pc.symm
  have eq := (Control.same_trace s t pc).1
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

#print axioms Seed.start
#print axioms Cursor.effect
#print axioms Cursor.path
#print axioms Cursor.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
