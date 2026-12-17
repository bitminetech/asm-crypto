import Proofs.KzgComputeKzgProof.RISCVTransfer
import Proofs.KzgComputeKzgProof.RISCVClose
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

open Crypto.Kzg.Fft (Canonical)
open Crypto.Kzg.ComputeCells (fields)
open EthLib.Cryptography.Kzg (TrustedSetup)
def codeFor (s : CPU) := BlobToPoly.status (fields (source s))

variable {base : Addr} {s t u v : CPU} {size : Nat}

structure ParsePoint (c : Invocation rom base s size) (v : CPU) : Prop where
  call : AtCall c v
  args : ParseArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 72#64
  setup : v.reg 9#5 = (buffers s size).settings
  dest : v.reg 21#5 = (buffers s size).output.base
  poly : v.reg 23#5 = (buffers s size).poly.base
  z : v.reg 19#5 = (buffers s size).z
  y : v.reg 22#5 = (buffers s size).y
  same : OutputSame c v

structure Decision (c : Invocation rom base s size) (v : CPU) : Prop where
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.pc = base + (if codeFor s = 0 then 74#64 else 136#64)
  status : v.reg 10#5 = codeFor s
  setup : v.reg 9#5 = (buffers s size).settings
  dest : v.reg 21#5 = (buffers s size).output.base
  poly : v.reg 23#5 = (buffers s size).poly.base
  z : v.reg 19#5 = (buffers s size).z
  y : v.reg 22#5 = (buffers s size).y
  accepted : codeFor s = 0 → Parsed (buffers s size) (source s) v.mem

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

theorem Decision.failed {st : TrustedSetup} (p : Decision c u) (bad : codeFor s ≠ 0) : Restoring c st u 136 := by
  have status : codeFor s = 10 := by
    have possible (xs : List (Vector UInt8 32)) :
        BlobToPoly.status xs ≠ 0 → BlobToPoly.status xs = 10 := by
      unfold BlobToPoly.status
      split <;> simp
    exact possible _ bad
  refine ⟨p.idle.toIntact,p.resume,?_,.inl rfl,?_,fun _ => p.same⟩
  · rw [p.site,if_neg bad]
  · rw [answer,p.status,if_neg bad,status]
    exact rejected p.fit bad

theorem Public.code (same : Public s t size) : codeFor s = codeFor t := by
  rw [codeFor,codeFor,same.blob]

theorem Public.parse (same : Public s t size) (a : ParsePoint c u) (b : ParsePoint d v) :
    Crypto.Kzg.BlobToPoly.RISCV64.SamePublic (parser a.call a.args) (parser b.call b.args) := by
  have blob := (a.intact.blob a.args).trans (same.blob.trans (b.intact.blob b.args).symm)
  refine ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
    a.args.poly.trans ((congrArg (·.poly.base) same.areas).trans b.args.poly.symm),
    a.args.input.trans ((congrArg (·.input.base) same.areas).trans b.args.input.symm),
    a.args.count.trans b.args.count.symm,rfl,a.link.trans b.link.symm,?_⟩
  exact (input_eq (c := parser a.call a.args) rfl).trans
    ((congrArg fields blob).trans (input_eq (c := parser b.call b.args) rfl).symm)

#print axioms Public.parse

end Crypto.Kzg.ComputeKzgProof.RISCV64
