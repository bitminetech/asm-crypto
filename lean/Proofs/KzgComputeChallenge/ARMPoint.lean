import Proofs.KzgComputeChallenge.ARMHistory
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

open Crypto.Kzg.Fft (Canonical)
open Crypto.Kzg.ComputeCells (fields)
open Crypto.Kzg.ComputeCells.ARM64 (inputBlob input_eq)

def codeFor (s : State) := BlobToPoly.status (fields (inputBlob s))

variable {base : Word} {s t u v : State} {size : Nat}

structure ParsePoint (c : Invocation rom base s size) (v : State) : Prop where
  call : AtCall c v
  args : ParseArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 84#64
  blob : v.readReg64 .x19 = (buffers s size).input.base
  commitment : v.readReg64 .x20 = (buffers s size).commit.base
  dest : v.readReg64 .x22 = (buffers s size).output.base
  poly : v.readReg64 .x23 = (buffers s size).poly.base
  same : OutputSame c v

structure Decision (c : Invocation rom base s size) (v : State) : Prop where
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.pc = base + (if codeFor s = 0 then 88#64 else 156#64)
  status : v.readReg64 .x0 = codeFor s
  blob : v.readReg64 .x19 = (buffers s size).input.base
  commitment : v.readReg64 .x20 = (buffers s size).commit.base
  dest : v.readReg64 .x22 = (buffers s size).output.base
  poly : v.readReg64 .x23 = (buffers s size).poly.base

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

end Crypto.Kzg.ComputeChallenge.ARM64
