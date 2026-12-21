import Proofs.KzgVerifyBlobKzgProofBatch.X86Shift
import Proofs.BlsXmd.X86Hash

set_option autoImplicit false
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
open X86
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.BlsXmd.X86_64 (stable_of_platform)

theorem platform {α : Type} {images : Family α} {auth : Crypto.Baseline.Authority}
    {s t : Cpu} {events} (path : LinkedReplay images auth s events t) :
    stablePlatform t = stablePlatform s :=
  stable_of_platform path.keeps_platform

#print axioms platform
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
