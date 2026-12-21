import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerImage

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open Crypto.Kzg.FrMul.RISCV64 (Invocation leftRegion rightRegion resultRegion stackRegion)
open VerifyBlobKzgProofBatch.RISCV64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.RISCV64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : CPU} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : CPU}

open Crypto.Poly1305.RISCV64 (execute)

def advance (s : CPU) := execute (code .back) s
def backLog (s : CPU) := observations (code .back) s

structure Back (c : Context) (l : Layout) (v : Input) (k : Stack)
    (p : Prefix) (x : Fr) (i : Nat) (s : CPU) : Prop where
  pc : s.pc = c.base + 600#64
  image : Installed c s
  bank : Bank l v k p s
  data : Progress l v x (i+1) s.mem
  idx : (s.reg 25).toNat = i
  dest : s.reg 26 = (cell l v 0).base

theorem Back.effect (h : Back c l v k p x i s) :
    (advance s).pc = c.base + 574#64 ∧ Arrays.Keep s (advance s) ∧
    (advance s).mem = s.mem ∧
    (advance s).reg 25 = s.reg 25 + 1 ∧ (advance s).reg 26 = s.reg 26 := by
  simp only [advance,Control.advance,h.pc,BitVec.add_assoc]
  simp (config := {decide := true}) [Arrays.Keep,CPU.reg,CPU.put]

theorem Back.path (h : Back c l v k p x i s) : Path c s (backLog s) (advance s) :=
  replay (c := c) .back s h.pc h.image ⟨rfl,rfl,trivial⟩

theorem Back.pair (h : Back c l v k p x i s) (g : Back c l v k p x i t) :
    ∃ log, Path c s log (advance s) ∧ Path c t log (advance t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have eq : backLog s = backLog t := (Control.same_trace s t pc).2
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

theorem Back.nextIndex (h : Back c l v k p x i s) : ((advance s).reg 25).toNat = i+1 := by
  have bound := h.data.bound
  have count := h.bank.count
  rw [h.effect.2.2.2.1,BitVec.toNat_add,h.idx]
  change (i + 1) % 2^64 = i+1
  omega

#print axioms Back.effect
#print axioms Back.path
#print axioms Back.pair
#print axioms Back.nextIndex
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
