import Proofs.KzgComputeBlobKzgProof.ARMTransfer
import Proofs.KzgComputeBlobKzgProof.ARMValidateNext
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

open Crypto.Kzg.Fft (Canonical)
open Crypto.Kzg.ComputeCells (fields)
open EthLib.Cryptography.Kzg (TrustedSetup)
def codeFor (s : State) := BlobToPoly.status (fields (source s))

variable {base : Word} {s t u v : State} {size : Nat}

structure ParsePoint (c : Invocation rom base s size) (v : State) : Prop where
  call : AtCall c v
  args : ParseArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 104#64
  setup : v.readReg64 .x19 = (buffers s size).settings
  dest : v.readReg64 .x23 = (buffers s size).output.base
  poly : v.readReg64 .x24 = (buffers s size).poly.base
  z : v.readReg64 .x21 = (buffers s size).z
  scalar : v.readReg64 .x25 = (buffers s size).scalar.base
  inputPtr : v.readReg64 .x20 = (buffers s size).input.base
  valid : pointCode s = 0
  same : OutputSame c v

structure Decision (c : Invocation rom base s size) (v : State) : Prop where
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.pc = base + (if codeFor s = 0 then 108#64 else 184#64)
  status : v.readReg64 .x0 = codeFor s
  setup : v.readReg64 .x19 = (buffers s size).settings
  dest : v.readReg64 .x23 = (buffers s size).output.base
  poly : v.readReg64 .x24 = (buffers s size).poly.base
  z : v.readReg64 .x21 = (buffers s size).z
  scalar : v.readReg64 .x25 = (buffers s size).scalar.base
  inputPtr : v.readReg64 .x20 = (buffers s size).input.base
  valid : pointCode s = 0
  accepted : codeFor s = 0 → Parsed (buffers s size) (source s) v.mem

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

theorem Public.code (same : Public s t size) : codeFor s = codeFor t := by
  rw [codeFor,codeFor,same.blob]

theorem Public.parse (same : Public s t size) (a : ParsePoint c u) (b : ParsePoint d v) :
    Crypto.Kzg.BlobToPoly.ARM64.SamePublic (parser a.call a.args) (parser b.call b.args) := by
  have blob := (a.intact.blob a.args).trans (same.blob.trans (b.intact.blob b.args).symm)
  refine ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
    a.args.poly.trans ((congrArg (·.poly.base) same.areas).trans b.args.poly.symm),
    a.args.input.trans ((congrArg (·.input.base) same.areas).trans b.args.input.symm),
    a.args.count.trans b.args.count.symm,rfl,a.link.trans b.link.symm,?_⟩
  exact (input_eq (c := parser a.call a.args) rfl).trans
    ((congrArg fields blob).trans (input_eq (c := parser b.call b.args) rfl).symm)

#print axioms Public.parse

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
