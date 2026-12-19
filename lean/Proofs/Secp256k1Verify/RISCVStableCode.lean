import Proofs.Secp256k1Verify.Stable
import Proofs.Secp256k1Verify.RISCVScalarEntry

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Images Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)

def CodeClear {Image : Type} (sp : BitVec 64) (depth : Nat) (images : Images Image) :=
  ∀ i, ClearRange sp depth (images.address i) (byteLength (images.bytes i))

theorem stable_code {Image : Type} {images : Images Image} {sp depth m n} (h : Stable m n sp depth)
    (away : CodeClear sp depth images) (start : Loaded images m) : Loaded images n := by
  constructor
  · intro r i hi
    exact (congrArg UInt8.ofBitVec (h.read8 (away r) i hi)).trans (start.bytes r i hi)
  · intro r i hi
    have cell := h.range (away r) i hi
    simpa only [Arm64.Memory.perm,cell] using start.readOnly r i hi

theorem stable_exec {bytes base sp depth} {s t : CPU} (h : Stable s.mem t.mem sp depth)
    (away : ClearRange sp depth base (byteLength bytes)) (start : CodeGrants bytes base s) :
    CodeGrants bytes base t := ⟨start.align,(h.exec away).trans start.executable⟩

end Crypto.Secp256k1.Verify.RISCV64
