import Proofs.BlsMiller.X86Authority
import Proofs.BlsMiller.ARMView

set_option autoImplicit false
namespace Crypto.BlsMiller.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG2Double (pointValue pointRegion)

theorem output_agrees {scope : BorrowScope} {p : Val} {m n : Mem}
    (cells : KeepsBorrowed scope m.read n.read) (valid : (pointRegion p).Valid)
    (held : ∀ addr, (pointRegion p).Contains addr → scope.protected addr) :
    pointValue (byteView n) p = pointValue (byteView m) p := by
  apply Crypto.BlsMiller.ARM64.output_agrees _ valid held
  intro addr hit
  simp only [byteView,Arm64.Memory.ofFn,cells addr hit]

#print axioms output_agrees

end Crypto.BlsMiller.X86_64
