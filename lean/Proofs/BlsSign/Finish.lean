import Proofs.BlsSign.Product

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsSign

open Crypto.Baseline (Address)
open Crypto.BlsG2Double (readPoint)
open Crypto.BlsG2Compress (outputBytes)
open Crypto.BlsHashToG2Point (Retained savedAt)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsSecretKey (KeyBytes)

variable {l : Layout} {key : KeyBytes} {top : Address} {depth child saved : Nat}
  {m n o : Arm64.Memory}

theorem Product.finish (v : Space l top depth) (fits : l.fits) (bound : saved + child ≤ depth)
    (before : Hashed l top depth m n) (h : Product l key n)
    (encoded : outputBytes o l.output = BlsG2Compress.reference (readPoint n l.product))
    (access : Retained n o)
    (frame : ∀ p, ¬l.out.Contains p → ¬(stackRegion (savedAt top saved) child).Contains p →
      o.cells p = n.cells p) :
    Answer l key top depth m o 0#64 ∧ Same n o (stackRegion top saved) := by
  obtain ⟨k,_,valid,hashed,mul⟩ := h
  refine ⟨Answer.completed fits valid hashed mul encoded (before.access.trans access) ?_,?_⟩
  · exact fun q w out st =>
      (frame q out (fun hit => st (v.below bound hit))).trans (before.frame q w st)
  · exact fun q hit => frame q (fun z => v.output q ⟨v.sub (by omega : saved ≤ depth) hit,z⟩)
      (fun z => v.slots bound q ⟨hit,z⟩)

#print axioms Product.finish

end Crypto.BlsSign
