import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleBack

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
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

open VerifyBlobKzgProofBatch.X86_64.Multiply (cost)
attribute [local irreducible] back powered multiplied mulEntry entered

structure ProductAccess (c : Context) (s : Cpu) : Prop where
  rights : Grants c .mul s
  target : canonical (CellRoutine.target (call c.adx .mul) c.base) = true
  push : PermittedAccesses c.auth (mulArgs s) (Calls.call (call c.adx .mul)) (Calls.callPush (mulArgs s))
  child : ∃ child : Crypto.Kzg.FrMul.X86_64.Invocation (mulBase c), child.cpu = mulEntry c s ∧ child.authority = c.auth

structure Permit (c : Context) (s : Cpu) : Prop where
  request : Nonempty (Request c s)
  image : Installed c (powered c s)
  first : ProductAccess c (powered c s)
  after : Installed c (multiplied c (powered c s))
  target : canonical (c.base + 1671#64) = true
  rights : Grants c .back (multiplied c (powered c s))

theorem Permit.mul (b : Permit c s) (h : Tick c l v p y es u i (powered c s)) :
    MulSite c l v p y es u i (powered c s) :=
  ⟨⟨h,b.first.rights,b.first.target,b.first.push⟩,b.first.child⟩

def next (c : Context) (s : Cpu) := back (multiplied c (powered c s))
def cycleCost := 9 + powerCost + 8 + cost + 2

structure Turn (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i : Nat) (s : Cpu) (log : Events) : Prop where
  visit : Visit c l v p y es u i s
  site : MulSite c l v p y es u i (powered c s)
  last : Back c l v p y es u i (multiplied c (powered c s))
  ran : ∃ (r : Request c s), ∃ head pow mid mul tail,
    log = head ++ pow ++ mid ++ mul ++ tail ∧
    Path c s head (entered c s) ∧ PowerRun r pow ∧
    Path c (powered c s) mid (mulEntry c (powered c s)) ∧
    VerifyBlobKzgProofBatch.X86_64.Multiply.Run site.child mul ∧
    Path c (multiplied c (powered c s)) tail (next c s)
  bound : log.length ≤ cycleCost

variable {log : Events} (h : Turn c l v p y es u i s log)
include h

theorem Turn.resume : Cursor c l v p y es u (i+1) (next c s) := h.last.next

theorem Turn.keep : Arrays.Keep s (next c s) := by
  obtain ⟨_,_,_,_,_,_,_,_,pow,_,mul,_⟩ := h.ran
  exact ((h.visit.saved pow).trans (h.site.saved mul)).trans h.last.effect.2.1

#print axioms Permit.mul
#print axioms Turn.resume
#print axioms Turn.keep
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
