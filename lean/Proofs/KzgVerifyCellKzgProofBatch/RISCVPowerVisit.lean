import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerArgs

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

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : CPU}

structure Visit (c : Context) (l : Layout) (v : Input) (k : Stack)
    (p : Prefix) (x : Fr) (i : Nat) (s : CPU) : Prop where
  cursor : Cursor c l v k p x (i+1) s
  lt : i+1 < v.commitments.size

attribute [local irreducible] args tested

theorem Visit.pc (h : Visit c l v k p x i s) :
    (tested s).pc = c.base + 578#64 := by
  rw [h.cursor.effect.2.2.1,if_pos h.lt]

theorem Visit.bank (h : Visit c l v k p x i s) : Bank l v k p (tested s) := by
  refine h.cursor.bank.transfer h.cursor.effect.1 ?_
  rw [h.cursor.effect.2.1]
  exact fun _ _ => rfl

theorem Visit.output_eq (h : Visit c l v k p x i s) : output (tested s) = (cell l v (i+1)).base := by
  have idx := congrArg (BitVec.ofNat 64) h.cursor.idx
  simp at idx
  change s.reg 25 = _ at idx
  rw [output,h.cursor.effect.2.2.2.2,h.cursor.dest,h.cursor.effect.2.2.2.1,idx,BitVec.add_comm,shifted]

theorem Visit.ready (h : Visit c l v k p x i s) :
    Arrays.Keep s (args (tested s)) ∧ (args (tested s)).mem = s.mem ∧
    (args (tested s)).pc = c.base + 596#64 ∧
    (args (tested s)).reg 10 = (cell l v i).base ∧
    (args (tested s)).reg 11 = (Transcript.field l v).base ∧
    (args (tested s)).reg 12 = (cell l v (i+1)).base := by
  obtain ⟨keep,mem,pc,a,b,d,_⟩ := args_effect (tested s)
  rw [h.output_eq,previous] at a
  rw [h.bank.work] at b
  exact ⟨h.cursor.effect.1.trans keep,mem.trans h.cursor.effect.2.1,
    by rw [pc,h.pc,BitVec.add_assoc];rfl,a,b.trans (field l v),d.trans h.output_eq⟩

#print axioms Visit.pc
#print axioms Visit.bank
#print axioms Visit.output_eq
#print axioms Visit.ready
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
