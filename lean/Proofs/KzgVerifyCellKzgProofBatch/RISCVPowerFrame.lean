import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerProduct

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

open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (location)
attribute [local irreducible] args tested launch result

theorem Visit.stack_eq (h : Visit c l v (stack u) p x i s) :
    stackRegion (launch c s) = Crypto.HMACSHA256.stackRegion (stack u).child 80 := by
  unfold stackRegion Crypto.Kzg.FrMul.RISCV64.savedStack
  rw [h.fields.2.2.2.1]
  simp [Stack.child,stack,Crypto.HMACSHA256.stackRegion]

theorem Visit.launched (h : Visit c l v (stack u) p x i s) (q : Address)
    (_away : ¬(stack u).returnSlot.Contains q) :
    (launch c s).mem.cells q = s.mem.cells q := by
  have eq (z : CPU) : (Calls.entered call c.base z).mem = z.mem := by
    simp (config := {decide := true}) [Calls.entered,CPU.put]
  unfold launch
  rw [eq,h.ready.2.1]

theorem Site.frame (h : Site c l v u p x i s) (q : Address)
    (away : ¬(cell l v (i+1)).Contains q) (link : ¬(stack u).returnSlot.Contains q)
    (child : ¬(Crypto.HMACSHA256.stackRegion (stack u).child 80).Contains q) :
    (result c s).mem.cells q = s.mem.cells q :=
  (h.written.2 q away (by rw [h.visit.stack_eq]; exact child)).trans (h.visit.launched q link)

theorem Site.localFrame (h : Site c l v u p x i s) :
    Unchanged s.mem (result c s).mem (stack u).localFrame := by
  have room := h.visit.cursor.bank.room
  intro q hit
  refine h.frame q ?_ (fun bad => Stack.link_local room.space.room q ⟨bad,hit⟩)
    (fun bad => Stack.child_local room.space.room (by change 80 ≤ 3776; decide) q ⟨bad,hit⟩)
  exact fun bad => room.space.scratch q ⟨Stack.local_in room.space.room q hit,
    (Columns.usable room.space.valid room.ready 5 (by decide)).inside q
      ((location room h.visit.lt).2.1 q bad)⟩

theorem Site.outside (h : Site c l v u p x i s) (q : Address)
    (away : ¬(cell l v (i+1)).Contains q) (off : ¬(stack u).full.Contains q) :
    (result c s).mem.cells q = s.mem.cells q := by
  have fit := h.visit.bank.room.space.room
  exact h.frame q away (fun bad => off (Stack.link_in fit q bad))
    (fun bad => off (Stack.child_in fit (by change 80 ≤ 3776; decide) q bad))

#print axioms Visit.launched
#print axioms Site.frame
#print axioms Site.localFrame
#print axioms Site.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
