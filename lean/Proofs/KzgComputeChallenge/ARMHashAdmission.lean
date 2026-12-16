import Proofs.KzgComputeChallenge.ARMHashEntry

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure ComputeImage (image : Image) (base : Word) (cpu : State) : Prop where
  baseAligned : base.toNat % 16 = 0
  load : ∀ r, (text image base r).CodeLoaded cpu.mem
  domainLow : cpu.mem.read64 (domainRegion base).base = 0x4556424f4c425346#64
  domainHigh : cpu.mem.read64 ((domainRegion base).base + 8#64) = 0x5f31565f59464952#64
  radix : (readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.radixRegion (address image base .digest)).base).value =
    Crypto.Kzg.FrFromDigest.radixSquared
  modulus : readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.constantsRegion (address image base .digest)).base =
    Crypto.Kzg.FrSub.modulusWords
  inverse : cpu.mem.read64 ((Crypto.Kzg.FrFromDigest.ARM64.constantsRegion
    (address image base .digest)).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

end Crypto.Kzg.Challenge.ARM64

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s t u v : State} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

variable {image : HashImage}

structure HashLoad (image : HashImage) (c : Invocation rom base s size) : Prop where
  covered : CoversHash rom image base
  placed : ∀ u, SameImage rom base s u →
    Crypto.Kzg.Challenge.ARM64.ComputeImage image (hashBase base) u

variable (load : HashLoad image c) (a : Hashing c u)

noncomputable def hashInput (load : HashLoad image c) (a : Hashing c u) :
    Crypto.Kzg.Challenge.ARM64.Full image (hashBase base) := by
  have img := load.placed u a.call.fixed
  have route := a.args.delegate a.call load.covered
  refine {
    cpu := u
    blob := inputBlob s
    commitment := commitment s
    pc := a.args.pc
    stackAligned := a.call.align
    stackAvailable := Nat.le_trans (by decide) a.call.room
    returnAligned := a.call.link
    aligned := a.args.aligned a.call
    valid := a.args.valid a.call load.covered
    borrow := a.args.borrow a.call load.covered
    resultWork := a.args.digest_work a.call
    frameResult := a.args.stack_digest a.call
    frameWork := a.args.stack_work a.call
    running := a.call.live
    readable := fun p hit => a.call.read p (route.protects p hit)
    write := fun p hit => a.call.write p (route.exclusive p hit)
    blobBytes := a.args.blob_bytes a.intact
    commitmentBytes := a.args.key_bytes a.intact
    enough := by rw [a.args.work,a.header];decide
    baseAligned := img.baseAligned
    load := img.load
    domainLow := img.domainLow
    domainHigh := img.domainHigh
    radix := img.radix
    modulus := img.modulus
    inverse := img.inverse
  }

#print axioms hashInput
end Crypto.Kzg.ComputeChallenge.ARM64
