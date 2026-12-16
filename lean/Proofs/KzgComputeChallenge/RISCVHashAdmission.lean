import Proofs.KzgComputeChallenge.RISCVHashEntry
import Proofs.BlsFp12Mul.ARMViewReplay
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (codeEnd)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.HMACSHA256.RISCV64 (ShaCode)

structure ComputeImage (image : Image) (base : Addr) (cpu : CPU) : Prop where
  baseAligned : base.toNat % 8 = 0
  wrapper : loaded image.chunks base cpu
  wrapperExecutable : cpu.mem.canExec base (byteLength image.chunks + 2) = true
  hash : ShaCode (hashTarget image base) cpu.mem
  domainLow : cpu.mem.read64 (domainRegion base).base = 0x4556424f4c425346#64
  domainHigh : cpu.mem.read64 ((domainRegion base).base + 8#64) = 0x5f31565f59464952#64
  digestImage : Digest.Loaded (digestBase image base) cpu
  digestAlign : (digestBase image base).toNat % 2 = 0
  multiplyAlign : (Crypto.Kzg.FrFromDigest.RISCV64.multiplyBase (digestBase image base)).toNat % 2 = 0
  radixAlign : (Crypto.Kzg.FrFromDigest.RISCV64.radixRegion (digestBase image base)).base.toNat % 8 = 0
  constantsAlign : (Crypto.Kzg.FrFromDigest.RISCV64.constantRegion (digestBase image base)).base.toNat % 8 = 0
  hashExecutable : cpu.mem.canExec (hashTarget image base) (codeEnd + 2) = true
  digestExecutable : ∀ i : Crypto.Kzg.FrFromDigest.RISCV64.Image,
    cpu.mem.canExec (Crypto.Kzg.FrFromDigest.RISCV64.imageRegion (digestBase image base) i).base
      (Crypto.Kzg.FrFromDigest.RISCV64.imageRegion (digestBase image base) i).bytes = true

end Crypto.Kzg.Challenge.RISCV64

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s t u v : CPU} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

variable {image : HashImage}

open Crypto.BlsFp6Mul.RISCV64 (view restricted_scope restricted_read64 restricted_read8)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)

noncomputable def hashView (image : HashImage) (base : Addr) (u : CPU) :=
  view (Crypto.Kzg.Challenge.RISCV64.scope image (hashBase base) u) u

structure HashLoad (image : HashImage) (c : Invocation rom base s size) : Prop where
  covered : CoversHash rom image base
  placed : ∀ u, SameImage rom base s u →
    Crypto.Kzg.Challenge.RISCV64.ComputeImage image (hashBase base) (hashView image base u)

variable (load : HashLoad image c) (a : Hashing c u)

noncomputable def hashInput (load : HashLoad image c) (a : Hashing c u) :
    Crypto.Kzg.Challenge.RISCV64.FullInvocation image (hashBase base) := by
  have img := load.placed u a.call.fixed
  have route := a.args.delegate a.call load.covered
  refine {
    cpu := hashView image base u
    blob := inputBlob s
    commitment := commitment s
    pc := a.args.pc
    stackAligned := a.call.align
    availableStack := Nat.le_trans (by decide) a.call.room
    returnAligned := a.call.link
    aligned := a.args.aligned a.call
    valid := a.args.valid a.call load.covered
    borrow := a.args.borrow a.call load.covered
    resultWork := a.args.digest_work a.call
    stackResult := a.args.stack_digest a.call
    stackWork := a.args.stack_work a.call
    readable := fun p hit => restrict_byte_read hit (a.call.read p (route.protects p hit))
    writable := fun p hit => restrict_byte_write hit (a.call.write p (route.exclusive p hit))
    permissions := restricted_scope _ _
    blobBytes := fun i => (restricted_read8 _ u.mem _).trans (a.args.blob_bytes a.intact i)
    commitmentBytes := fun i => (restricted_read8 _ u.mem _).trans (a.args.key_bytes a.intact i)
    enough := by
      change 131240 ≤ ((hashView image base u).mem.read64 (u.reg 12#5)).toNat
      rw [a.args.work]
      simp only [hashView,Crypto.BlsFp6Mul.RISCV64.view_mem,restricted_read64,a.header]
      decide
    baseAligned := img.baseAligned
    wrapper := img.wrapper
    wrapperExecutable := img.wrapperExecutable
    hash := img.hash
    domainLow := img.domainLow
    domainHigh := img.domainHigh
    digestImage := img.digestImage
    digestAlign := img.digestAlign
    multiplyAlign := img.multiplyAlign
    radixAlign := img.radixAlign
    constantsAlign := img.constantsAlign
  }

#print axioms hashInput
end Crypto.Kzg.ComputeChallenge.RISCV64
