import Proofs.KzgVerifyCellKzgProofBatch.X86PowerArgs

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

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : Cpu}

structure Visit (c : Context) (l : Layout) (v : Input) (k : Stack)
    (p : Prefix) (x : Fr) (i : Nat) (s : Cpu) : Prop where
  cursor : Cursor c l v k p x (i+1) s
  lt : i+1 < v.commitments.size
  test : Test c s
  rights : Grants c .args (tested s)
  target : canonical (CellRoutine.target call c.base) = true
  push : PermittedAccesses c.auth (args (tested s)) (Calls.call call) (Calls.callPush (args (tested s)))

attribute [local irreducible] args tested

theorem Visit.pc (h : Visit c l v k p x i s) :
    (tested s).rip = c.base + 888#64 := by
  rw [(h.cursor.effect h.test).2.2.1,if_pos h.lt]

theorem Visit.bank (h : Visit c l v k p x i s) : Bank l v k p (tested s) := by
  refine h.cursor.bank.transfer (h.cursor.effect h.test).1 ?_
  rw [(h.cursor.effect h.test).2.1]
  exact fun _ _ => rfl

theorem Visit.live (h : Visit c l v k p x i s) : (tested s).ms = none :=
  (h.cursor.effect h.test).1.2.2.2.2.2.2.2.trans h.cursor.live

theorem Visit.output_eq (h : Visit c l v k p x i s) : output (tested s) = (cell l v (i+1)).base := by
  have idx := congrArg (BitVec.ofNat 64) h.cursor.idx
  simp at idx
  rw [output,h.bank.dest,(h.cursor.effect h.test).2.2.2,idx,shifted]

theorem Visit.ready (h : Visit c l v k p x i s) :
    Arrays.Keep s (args (tested s)) ∧ (args (tested s)).mem = s.mem ∧
    (args (tested s)).rip = c.base + 911#64 ∧
    (args (tested s)).regs.get .rdi = (cell l v i).base ∧
    (args (tested s)).regs.get .rsi = (Transcript.field l v).base ∧
    (args (tested s)).regs.get .rdx = (cell l v (i+1)).base := by
  obtain ⟨keep,mem,pc,a,b,d⟩ := args_effect (tested s) h.live
  rw [h.output_eq,previous] at a
  rw [h.bank.work] at b
  exact ⟨(h.cursor.effect h.test).1.trans keep,mem.trans (h.cursor.effect h.test).2.1,
    by rw [pc,h.pc,BitVec.add_assoc];rfl,a,b.trans (field l v),d.trans h.output_eq⟩

#print axioms Visit.pc
#print axioms Visit.bank
#print axioms Visit.output_eq
#print axioms Visit.ready
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
