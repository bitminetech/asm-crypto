import Proofs.KzgVerifyCellKzgProofBatch.X86PowerProduct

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

open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (location)
attribute [local irreducible] args tested launch result

theorem Visit.stack_eq (h : Visit c l v (stack u) p x i s) :
    scratchRegion (launch c s) = Crypto.HMACSHA256.stackRegion (stack u).child 40 := by
  unfold scratchRegion Crypto.Kzg.FrMul.X86_64.savedBase
  rw [h.fields.2.2.2.1]
  rfl

theorem Visit.launched (h : Visit c l v (stack u) p x i s) (q : Address)
    (away : ¬(stack u).returnSlot.Contains q) :
    (byteView (launch c s).mem).cells q = (byteView s.mem).cells q := by
  have pos : (launch c s).regs.get .rsp = (args (tested s)).regs.get .rsp - 8#64 := by
    unfold launch
    simp [Calls.entered]
  have mem : (launch c s).mem =
      (args (tested s)).mem.writeSize .q ((launch c s).regs.get .rsp) (CellRoutine.link 5 call c.base) := by
    rw [pos]; unfold launch; rfl
  have miss : ¬(linkRegion (launch c s)).Contains q := by
    rw [linkRegion,h.fields.2.2.2.1]
    exact away
  rw [mem,h.ready.2.1,Crypto.X86_64.byteView_write64]
  exact Crypto.BlsPairingCheck.outside_store _ _ h.frame.2.2.2.2.1 q miss

theorem Site.frame (h : Site c l v u p x i s) (q : Address)
    (away : ¬(cell l v (i+1)).Contains q) (link : ¬(stack u).returnSlot.Contains q)
    (child : ¬(Crypto.HMACSHA256.stackRegion (stack u).child 40).Contains q) :
    (byteView (result c s).mem).cells q = (byteView s.mem).cells q :=
  (h.written.2 q away (by rw [h.visit.stack_eq]; exact child)).trans (h.visit.launched q link)

theorem Site.localFrame (h : Site c l v u p x i s) :
    Unchanged (byteView s.mem) (byteView (result c s).mem) (stack u).localFrame := by
  have room := h.visit.cursor.bank.room
  intro q hit
  refine h.frame q ?_ (fun bad => Stack.link_local room.space.room q ⟨bad,hit⟩)
    (fun bad => Stack.child_local room.space.room (by change 40 ≤ 3688; decide) q ⟨bad,hit⟩)
  exact fun bad => room.space.scratch q ⟨Stack.local_in room.space.room q hit,
    (Columns.usable room.space.valid room.ready 5 (by decide)).inside q
      ((location room h.visit.lt).2.1 q bad)⟩

theorem Site.outside (h : Site c l v u p x i s) (q : Address)
    (away : ¬(cell l v (i+1)).Contains q) (off : ¬(stack u).full.Contains q) :
    (byteView (result c s).mem).cells q = (byteView s.mem).cells q := by
  have fit := h.visit.bank.room.space.room
  exact h.frame q away (fun bad => off (Stack.link_in fit q bad))
    (fun bad => off (Stack.child_in fit (by change 40 ≤ 3688; decide) q bad))

#print axioms Visit.launched
#print axioms Site.frame
#print axioms Site.localFrame
#print axioms Site.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
