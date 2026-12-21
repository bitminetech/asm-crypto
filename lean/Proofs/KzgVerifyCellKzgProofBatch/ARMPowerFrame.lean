import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerProduct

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

open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (location)
attribute [local irreducible] args tested launch result

theorem Visit.launched (h : Visit c l v (stack u) p x i s) (q : Address)
    (_away : ¬(stack u).returnSlot.Contains q) :
    (launch c s).mem.cells q = s.mem.cells q := by
  have eq (z : State) : (Calls.entered call c.base z).mem = z.mem := rfl
  unfold launch
  rw [eq,h.ready.2.1]

theorem Site.frame (h : Site c l v u p x i s) (q : Address)
    (away : ¬(cell l v (i+1)).Contains q) (link : ¬(stack u).returnSlot.Contains q) :
    (result c s).mem.cells q = s.mem.cells q :=
  (h.written.2 q away).trans (h.visit.launched q link)

theorem Site.localFrame (h : Site c l v u p x i s) :
    Unchanged s.mem (result c s).mem (stack u).localFrame := by
  have room := h.visit.cursor.bank.room
  intro q hit
  refine h.frame q ?_ (fun bad => Stack.link_local room.space.room q ⟨bad,hit⟩)
  exact fun bad => room.space.scratch q ⟨Stack.local_in room.space.room q hit,
    (Columns.usable room.space.valid room.ready 5 (by decide)).inside q
      ((location room h.visit.lt).2.1 q bad)⟩

theorem Site.outside (h : Site c l v u p x i s) (q : Address)
    (away : ¬(cell l v (i+1)).Contains q) (off : ¬(stack u).full.Contains q) :
    (result c s).mem.cells q = s.mem.cells q := by
  have fit := h.visit.bank.room.space.room
  exact h.frame q away (fun bad => off (Stack.link_in fit q bad))

#print axioms Visit.launched
#print axioms Site.frame
#print axioms Site.localFrame
#print axioms Site.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
