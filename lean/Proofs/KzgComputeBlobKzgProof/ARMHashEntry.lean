import Proofs.KzgComputeBlobKzgProof.ARMHashBytes

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s t u v : State} {size tick : Nat}


structure Hashing (c : Invocation rom base s size) (v : State) : Prop where
  call : AtCall c v
  args : HashArgs base s v size
  intact : Intact c v
  header : v.mem.read64 (buffers s size).transcript.base = 131240#64
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 140#64
  setup : v.readReg64 .x19 = (buffers s size).settings
  poly : v.readReg64 .x24 = (buffers s size).poly.base
  blob : v.readReg64 .x20 = (buffers s size).input.base
  commitment : v.readReg64 .x21 = (buffers s size).encoded.base
  dest : v.readReg64 .x23 = (buffers s size).output.base
  scalar : v.readReg64 .x25 = (buffers s size).scalar.base
  parsed : Parsed (buffers s size) (source s) v.mem
  valid : Crypto.KzgValidateG1.status (commitmentBytes s) = 0
  same : OutputSame c v

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
