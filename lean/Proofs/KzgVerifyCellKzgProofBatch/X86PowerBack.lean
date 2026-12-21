import Proofs.KzgVerifyCellKzgProofBatch.X86PowerImage

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion stackRegion scratchRegion linkRegion)
open VerifyBlobKzgProofBatch.X86_64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.X86_64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : Cpu} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : Cpu}

open Crypto.ChaCha20.X86_64 (execute)

def advance (s : Cpu) := execute (code .back) s
def backLog (s : Cpu) := Native.eventsFor (code .back) s

structure Back (c : Context) (l : Layout) (v : Input) (k : Stack)
    (p : Prefix) (x : Fr) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + 916#64
  image : Installed c s
  bank : Bank l v k p s
  data : Progress l v x (i+1) (byteView s.mem)
  idx : (Rows.index s).toNat = i
  live : s.ms = none
  target : canonical (c.base + 876#64) = true
  rights : Grants c .back s

theorem Back.effect (h : Back c l v k p x i s) :
    (advance s).rip = c.base + 876#64 ∧ Arrays.Keep s (advance s) ∧
    (advance s).mem = s.mem.writeSize .q (Rows.addr s) (Rows.index s + 1) ∧
    Rows.index (advance s) = Rows.index s + 1 := by
  have target : canonical (s.rip + (-40#64)) = true := by
    rw [h.pc,BitVec.add_assoc];exact h.target
  simp only [advance,Control.advance _ h.live target,Rows.increased _ h.live,h.pc,BitVec.add_assoc]
  simp (config := {decide := true}) [Arrays.Keep,Rows.index,Rows.addr,Crypto.X86_64.read64_write64]

theorem Back.path (h : Back c l v k p x i s) : Path c s (backLog s) (advance s) :=
  replay (c := c) .back s h.pc h.image h.rights

theorem Back.pair (h : Back c l v k p x i s) (g : Back c l v k p x i t) :
    ∃ log, Path c s log (advance s) ∧ Path c t log (advance t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans g.bank.sp.symm
  have eq : backLog s = backLog t := by
    change Crypto.HMACSHA256.X86_64.rangeEvents (code .back) s = Crypto.HMACSHA256.X86_64.rangeEvents (code .back) t
    exact (Control.same_trace s t h.live g.live pc sp).2
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

theorem Back.nextIndex (h : Back c l v k p x i s) : (Rows.index (advance s)).toNat = i+1 := by
  have bound := h.data.bound
  have count := h.bank.count
  rw [h.effect.2.2.2,BitVec.toNat_add,h.idx]
  change (i + 1) % 2^64 = i+1
  omega

#print axioms Back.effect
#print axioms Back.path
#print axioms Back.pair
#print axioms Back.nextIndex
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
