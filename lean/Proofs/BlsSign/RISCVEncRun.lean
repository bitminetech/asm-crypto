import Proofs.BlsSign.RISCVCompressNative
import Proofs.BlsSign.RISCVEncEntry
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)

def EncInstalled (base : Address) (s : CPU) := ∃ c : BlsG2Compress.RISCV64.Caller base, c.cpu = s
abbrev EncRun := CompressRun

theorem EncArgs.paired (x : EncArgs l base a s) (y : EncArgs l base b t)
    (i : EncInstalled (compressBase base) s) (j : EncInstalled (compressBase base) t)
    (stack : a.reg 2 = b.reg 2) :
    ∃ u v e, List.length e ≤ compressBound ∧ EncRun (compressBase base) s e u ∧
      EncRun (compressBase base) t e v := by
  have same := x.stack.trans ((congrArg (fun r => savedAt r 144) stack).trans y.stack.symm)
  have src := x.input.trans y.input.symm
  have dst := x.output.trans y.output.symm
  have link := x.link.trans y.link.symm
  obtain ⟨c,rfl⟩ := i
  obtain ⟨d,rfl⟩ := j
  exact compress_pair c d ⟨same,src,dst,link⟩

#print axioms EncArgs.paired

end Crypto.BlsSign.RISCV64.Stages
