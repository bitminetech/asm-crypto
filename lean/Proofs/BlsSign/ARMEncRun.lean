import Proofs.BlsSign.ARMCompressNative
import Proofs.BlsSign.ARMEncEntry
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsSkToPk.ARM64 (secretOut)

def EncInstalled (base : Address) (s : State) := ∃ c : BlsG2Compress.ARM64.Caller base, c.cpu = s
abbrev EncRun := CompressRun

theorem EncArgs.paired (x : EncArgs l base a s) (y : EncArgs l base b t)
    (i : EncInstalled (compressBase base) s) (j : EncInstalled (compressBase base) t)
    (stack : a.sp = b.sp) :
    ∃ u v e, List.length e ≤ compressBound ∧ EncRun (compressBase base) s e u ∧
      EncRun (compressBase base) t e v := by
  have same := x.stack.trans ((congrArg (fun r => savedAt r 128) stack).trans y.stack.symm)
  have src := x.input.trans y.input.symm
  have dst := x.output.trans y.output.symm
  have link := x.link.trans y.link.symm
  obtain ⟨c,rfl⟩ := i
  obtain ⟨d,rfl⟩ := j
  exact compress_pair c d ⟨same,src,dst,link⟩

#print axioms EncArgs.paired

end Crypto.BlsSign.ARM64.Stages
