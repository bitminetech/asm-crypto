import Proofs.KzgComputeBlobKzgProof.X86HashBytes

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}


structure Hashing (c : Invocation rom profile base s size) (v : Cpu) : Prop where
  call : AtCall c v
  args : HashArgs base s v size
  intact : Intact c v
  header : v.mem.readSize .q (buffers s size).transcript.base = 131240#64
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 138#64
  setup : v.regs.get .rbx = (buffers s size).settings
  blob : v.regs.get .rbp = (buffers s size).input.base
  commitment : v.regs.get .r12 = (buffers s size).encoded.base
  dest : v.regs.get .r14 = (buffers s size).output.base
  poly : v.regs.get .r13 = (buffers s size).poly.base
  parsed : Parsed (buffers s size) (source s) (Crypto.X86_64.byteView v.mem)
  valid : Crypto.KzgValidateG1.status (commitmentBytes s) = 0
  same : OutputSame c v

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
