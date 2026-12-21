import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerArgs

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

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : State}

structure Visit (c : Context) (l : Layout) (v : Input) (k : Stack)
    (p : Prefix) (x : Fr) (i : Nat) (s : State) : Prop where
  cursor : Cursor c l v k p x (i+1) s
  lt : i+1 < v.commitments.size

attribute [local irreducible] args tested

theorem Visit.pc (h : Visit c l v k p x i s) :
    (tested s).pc = c.base + 740#64 := by
  rw [h.cursor.effect.2.2.1,if_pos h.lt]

theorem Visit.bank (h : Visit c l v k p x i s) : Bank l v k p (tested s) := by
  refine h.cursor.bank.transfer h.cursor.effect.1 ?_
  rw [h.cursor.effect.2.1]
  exact fun _ _ => rfl

theorem Visit.output_eq (h : Visit c l v k p x i s) : output (tested s) = (cell l v (i+1)).base := by
  have idx := congrArg (BitVec.ofNat 64) h.cursor.idx
  simp at idx
  rw [output,h.cursor.effect.2.2.2.2,h.cursor.dest,h.cursor.effect.2.2.2.1,idx,shifted]

theorem Visit.ready (h : Visit c l v k p x i s) :
    Arrays.Keep s (args (tested s)) ∧ (args (tested s)).mem = s.mem ∧
    (args (tested s)).pc = c.base + 756#64 ∧
    (args (tested s)).readReg64 .x0 = (cell l v i).base ∧
    (args (tested s)).readReg64 .x1 = (Transcript.field l v).base ∧
    (args (tested s)).readReg64 .x2 = (cell l v (i+1)).base := by
  obtain ⟨keep,mem,pc,a,b,d,_⟩ := args_effect (tested s)
  rw [h.output_eq,previous] at a
  rw [h.bank.work] at b
  exact ⟨h.cursor.effect.1.trans keep,mem.trans h.cursor.effect.2.1,
    by rw [pc,h.pc,BitVec.add_assoc];rfl,a,b.trans (field l v),d.trans h.output_eq⟩

#print axioms Visit.pc
#print axioms Visit.bank
#print axioms Visit.output_eq
#print axioms Visit.ready
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
