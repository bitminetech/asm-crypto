import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleBack

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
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

open VerifyBlobKzgProofBatch.ARM64.Multiply (cost)
attribute [local irreducible] back powered multiplied mulEntry entered

structure ProductAccess (c : Context) (s : State) : Prop where
  read : MulRead s
  child : ∃ child : Crypto.Kzg.FrMul.ARM64.Invocation (mulBase c), child.cpu = mulEntry c s

structure Permit (c : Context) (s : State) : Prop where
  request : Nonempty (Request c s)
  image : Installed c (powered c s)
  first : ProductAccess c (powered c s)
  after : Installed c (multiplied c (powered c s))

theorem Permit.mul (b : Permit c s) (h : Tick c l v p y es u i (powered c s)) :
    MulSite c l v p y es u i (powered c s) :=
  ⟨⟨h,b.first.read⟩,b.first.child⟩

def next (c : Context) (s : State) := back (multiplied c (powered c s))
def cycleCost := 7 + powerCost + 6 + cost + 2

structure Turn (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : State) (i : Nat) (s : State) (log : Events) : Prop where
  visit : Visit c l v p y es u i s
  site : MulSite c l v p y es u i (powered c s)
  last : Back c l v p y es u i (multiplied c (powered c s))
  ran : ∃ (r : Request c s), ∃ head pow mid mul tail,
    log = head ++ pow ++ mid ++ mul ++ tail ∧
    Path c s head (entered c s) ∧ PowerRun r pow ∧
    Path c (powered c s) mid (mulEntry c (powered c s)) ∧
    VerifyBlobKzgProofBatch.ARM64.Multiply.Run site.child mul ∧
    Path c (multiplied c (powered c s)) tail (next c s)
  bound : log.length ≤ cycleCost

variable {log : Events} (h : Turn c l v p y es u i s log)
include h

theorem Turn.resume : Cursor c l v p y es u (i+1) (next c s) := h.last.next

theorem Turn.keep : Arrays.Keep s (next c s) := by
  obtain ⟨_,_,_,_,_,_,_,_,pow,_,mul,_⟩ := h.ran
  exact ((h.visit.saved pow).trans (h.site.saved mul).1).trans h.last.effect.2.1

#print axioms Permit.mul
#print axioms Turn.resume
#print axioms Turn.keep
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
