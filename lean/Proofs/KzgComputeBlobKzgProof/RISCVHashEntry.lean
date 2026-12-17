import Proofs.KzgComputeBlobKzgProof.RISCVHashBytes

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s t u v : CPU} {size tick : Nat}

open Crypto.RISCV64.SailPort

structure Hashing (c : Invocation rom base s size) (v : CPU) : Prop where
  call : AtCall c v
  args : HashArgs base s v size
  intact : Intact c v
  header : v.mem.read64 (buffers s size).transcript.base = 131240#64
  anchor : Anchor s v
  link : v.reg 1#5 = base + 118#64
  setup : v.reg 9#5 = (buffers s size).settings
  poly : v.reg 22#5 = (buffers s size).poly.base
  blob : v.reg 18#5 = (buffers s size).input.base
  commitment : v.reg 19#5 = (buffers s size).encoded.base
  dest : v.reg 21#5 = (buffers s size).output.base
  scalar : v.reg 23#5 = (buffers s size).scalar.base
  parsed : Parsed (buffers s size) (source s) v.mem
  valid : Crypto.KzgValidateG1.status (commitmentBytes s) = 0
  same : OutputSame c v

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
