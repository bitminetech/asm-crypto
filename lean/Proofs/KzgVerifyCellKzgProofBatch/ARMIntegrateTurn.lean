import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateContinue

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open VerifyBlobKzgProofBatch.ARM64.Multiply (cost)
attribute [local irreducible] advance placed added multiplied addEntry mulEntry product total

structure ProductAccess (c : Context) (s : State) : Prop where
  read : ProductRead s
  child : ∃ child : Crypto.Kzg.FrMul.ARM64.Invocation (mulBase c), child.cpu = mulEntry c s

structure FinishAccess (c : Context) (s : State) : Prop where
  image : Installed c s
  read : TotalRead s
  child : ∃ child : Crypto.Kzg.FrAdd.ARM64.Invocation (addBase c), AtAdd c s child
  store : StoreAccess c (added c s)
  next : NextRights c (placed (added c s))

structure Permit (c : Context) (s : State) : Prop where
  first : ProductAccess c s
  last : FinishAccess c (multiplied c s)

theorem Permit.mul (b : Permit c s) (h : Tick c l v p y es u i j sum coeff s) (lt : j < 64) :
    MulSite c l v p y es u i j sum coeff s :=
  ⟨⟨h,lt,b.first.read⟩,b.first.child⟩

theorem Permit.add (b : Permit c s) (h : Term c l v p y es u i j sum coeff (multiplied c s)) :
    AddSite c l v p y es u i j sum coeff (multiplied c s) :=
  ⟨⟨h,b.last.image,b.last.read⟩,b.last.child⟩

def writeback (c : Context) (s : State) := placed (added c (multiplied c s))
def next (c : Context) (s : State) := advance (writeback c s)
def costPerTerm := 7 + cost + 5 + addCost + 6 + 3

structure Turn (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : State) (i j : Nat) (sum coeff : Array Fr) (s : State)
    (head mul mid add write tail : Events) : Prop where
  permit : Permit c s
  first : MulSite c l v p y es u i j sum coeff s
  last : AddSite c l v p y es u i j sum coeff (multiplied c s)
  prep : Path c s head (mulEntry c s)
  product : VerifyBlobKzgProofBatch.ARM64.Multiply.Run first.child mul
  middle : Path c (multiplied c s) mid (addEntry c (multiplied c s))
  total : AddRun c (multiplied c s) add
  copy : CopyPath c (added c (multiplied c s)) write
  step : Path c (writeback c s) tail (next c s)
  size : head.length + mul.length + mid.length + add.length + write.length + tail.length = costPerTerm

variable {head mul mid add write tail : Events}
  (h : Turn c l v p y es u i j sum coeff s head mul mid add write tail)
include h

theorem Turn.resume :
    Continue c l v p y es u i (j+1) sum coeff (next c s) :=
  (h.last.posted h.permit.last.store).resume h.permit.last.next

theorem Turn.keep : Arrays.Keep s (next c s) := by
  have before := (h.first.saved h.product).1
  have after := h.last.saved.1
  have store := (h.last.copy_regs h.permit.last.store.write).1
  exact ((before.trans after).trans store).trans
    (advance_effect _).1

#print axioms Permit.mul
#print axioms Permit.add
#print axioms Turn.resume
#print axioms Turn.keep
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
