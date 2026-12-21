import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerImage

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open EthLib.Cryptography.Bls (Fr)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.FrMul.ARM64 (Invocation leftRegion rightRegion resultRegion)
open VerifyBlobKzgProofBatch.ARM64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.ARM64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : State} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : State}


def advance (s : State) := runDecoded (code .back) s
def backLog (s : State) := decodedEvents (code .back) s

structure Back (c : Context) (l : Layout) (v : Input) (k : Stack)
    (p : Prefix) (x : Fr) (i : Nat) (s : State) : Prop where
  pc : s.pc = c.base + 760#64
  image : Installed c s
  bank : Bank l v k p s
  data : Progress l v x (i+1) s.mem
  idx : (s.readReg64 .x28).toNat = i
  dest : s.readReg64 .x27 = (cell l v 0).base
  live : s.status = .Running

theorem Back.effect (h : Back c l v k p x i s) :
    (advance s).pc = c.base + 732#64 ∧ Arrays.Keep s (advance s) ∧
    (advance s).mem = s.mem ∧
    (advance s).readReg64 .x28 = s.readReg64 .x28 + 1 ∧ (advance s).readReg64 .x27 = s.readReg64 .x27 := by
  simp only [advance,Control.advance,h.pc,BitVec.add_assoc]
  simp (config := {decide := true}) [Arrays.Keep,State.setPC,State.writeReg64,State.readReg64,RegFile.write,RegFile.read]

theorem Back.path (h : Back c l v k p x i s) : Path c s (backLog s) (advance s) :=
  replay (c := c) .back s h.pc h.image (h.effect.2.1.2.2.2.2.2.2.2.2.2.trans h.live)

theorem Back.pair (h : Back c l v k p x i s) (g : Back c l v k p x i t) :
    ∃ log, Path c s log (advance s) ∧ Path c t log (advance t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans g.bank.sp.symm
  have idx := BitVec.eq_of_toNat_eq (h.idx.trans g.idx.symm)
  have count := BitVec.eq_of_toNat_eq (h.bank.count.trans g.bank.count.symm)
  have eq : backLog s = backLog t := (Control.same_trace s t pc sp idx count).2
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

theorem Back.nextIndex (h : Back c l v k p x i s) : ((advance s).readReg64 .x28).toNat = i+1 := by
  have bound := h.data.bound
  have count := h.bank.count
  rw [h.effect.2.2.2.1,BitVec.toNat_add,h.idx]
  change (i + 1) % 2^64 = i+1
  omega

#print axioms Back.effect
#print axioms Back.path
#print axioms Back.pair
#print axioms Back.nextIndex
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
