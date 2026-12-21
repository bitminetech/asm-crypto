import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateContinue

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open VerifyBlobKzgProofBatch.X86_64.Multiply (cost)
attribute [local irreducible] advance placed added multiplied addEntry mulEntry product total

structure ProductAccess (c : Context) (s : Cpu) : Prop where
  rights : Grants c .product s
  target : canonical (CellRoutine.target (call c.adx .mul) c.base) = true
  push : PermittedAccesses c.auth (product s) (Calls.call (call c.adx .mul)) (Calls.callPush (product s))
  child : ∃ child : Crypto.Kzg.FrMul.X86_64.Invocation (mulBase c), child.cpu = mulEntry c s ∧ child.authority = c.auth

structure FinishAccess (c : Context) (s : Cpu) : Prop where
  image : Installed c s
  rights : Grants c .total s
  target : canonical (CellRoutine.target (call c.adx .add) c.base) = true
  push : PermittedAccesses c.auth (total s) (Calls.call (call c.adx .add)) (Calls.callPush (total s))
  child : ∃ child : Crypto.Kzg.FrAdd.X86_64.Invocation (addBase c), AtAdd c s child ∧ child.authority = c.auth
  store : StoreAccess c (added c s)
  next : NextRights c (placed (added c s))

structure Permit (c : Context) (s : Cpu) : Prop where
  first : ProductAccess c s
  last : FinishAccess c (multiplied c s)

theorem Permit.mul (b : Permit c s) (h : Tick c l v p y es u i j sum coeff s) (lt : j < 64) :
    MulSite c l v p y es u i j sum coeff s :=
  ⟨⟨h,lt,b.first.rights,b.first.target,b.first.push⟩,b.first.child⟩

theorem Permit.add (b : Permit c s) (h : Term c l v p y es u i j sum coeff (multiplied c s)) :
    AddSite c l v p y es u i j sum coeff (multiplied c s) :=
  ⟨⟨h,b.last.image,b.last.rights,b.last.target,b.last.push⟩,b.last.child⟩

def writeback (c : Context) (s : Cpu) := placed (added c (multiplied c s))
def next (c : Context) (s : Cpu) := advance (writeback c s)
def costPerTerm := 8 + cost + 7 + addCost + 5 + 5

structure Turn (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i j : Nat) (sum coeff : Array Fr) (s : Cpu)
    (head mul mid add write tail : Events) : Prop where
  permit : Permit c s
  first : MulSite c l v p y es u i j sum coeff s
  last : AddSite c l v p y es u i j sum coeff (multiplied c s)
  prep : Path c s head (mulEntry c s)
  product : VerifyBlobKzgProofBatch.X86_64.Multiply.Run first.child mul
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
  have posted := h.last.posted h.permit.last.store
  have before := (h.first.saved h.product)
  have after := h.last.saved
  have store := (h.last.copy_regs).1
  exact ((before.trans after).trans store).trans
    (advance_effect _ posted.live h.permit.last.next.target).1

#print axioms Permit.mul
#print axioms Permit.add
#print axioms Turn.resume
#print axioms Turn.keep
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
