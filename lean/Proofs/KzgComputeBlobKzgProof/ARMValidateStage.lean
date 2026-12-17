import Proofs.KzgComputeBlobKzgProof.ARMValidateRun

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


structure Validating (c : Invocation rom base s size) (v : State) : Prop where
  call : AtCall c v
  args : ValidateArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 84#64
  setup : v.readReg64 .x19 = (buffers s size).settings
  scalar : v.readReg64 .x25 = (buffers s size).scalar.base
  blob : v.readReg64 .x20 = (buffers s size).input.base
  commitment : v.readReg64 .x21 = (buffers s size).encoded.base
  dest : v.readReg64 .x23 = (buffers s size).output.base
  poly : v.readReg64 .x24 = (buffers s size).poly.base
  same : OutputSame c v

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

def validateLeg (base : Word) (s : State) : Trace := validateTrace base (localStack s)

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open EthLib.Cryptography.Kzg (Bytes48)

def readCommitment (s : State) (p : Address) : Bytes48 :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read8 (p + BitVec.ofNat 64 i.val))

theorem Intact.commitment_eq (h : Intact c u) :
    readCommitment u (buffers s size).encoded.base = commitmentBytes s := by
  unfold commitmentBytes Crypto.ChaCha20.readBytes readCommitment
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have same := h.shared _ (.inr (.inr (.inl (caller_region_contains_offset _ c.mapping.encoded i hi))))
  exact congrArg UInt8.ofBitVec (read8_of_cell _ same)


theorem Validating.bytes (a : Validating c u) :
    Crypto.BlsG1Uncompress.ARM64.inputBytes u = Crypto.Kzg.ComputeBlobKzgProof.ARM64.commitmentBytes s := by
  unfold Crypto.BlsG1Uncompress.ARM64.inputBytes
  rw [Crypto.BlsG1Uncompress.ARM64.read_word_bytes,Crypto.BlsG1Uncompress.ARM64.input,a.args.input]
  exact a.intact.commitment_eq

theorem Public.validate (same : Public s t size) (a : Validating c u) (b : Validating d v) :
    Crypto.BlsKeyValidatePoint.ARM64.SamePublic u v :=
  ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
    a.args.input.trans ((congrArg (·.encoded.base) same.areas).trans b.args.input.symm),
    a.args.point.trans ((congrArg (·.point.base) same.areas).trans b.args.point.symm),
    a.link.trans b.link.symm,a.bytes.trans (same.point.trans b.bytes.symm)⟩

theorem validation_pair (same : Public s t size) (a : Validating c u) (b : Validating d v)
    (left : ValidationLoad c) (right : ValidationLoad d)
    (env : Environment rom base s size) (alt : Environment rom base t size) (tick : Nat)
    : ∃ events x y, ValidateRun left a.call a.args env tick events x ∧
      ValidateRun right b.call b.args alt tick events y := by
  obtain ⟨x,y,events,p,q,bound,rx,ry,ax,ay⟩ := Crypto.KzgValidateG1.ARM64.validation_pair
    (validationCall left a.call a.args) (validationCall right b.call b.args)
    (validationEnv left a.call a.args env tick) (validationEnv right b.call b.args alt tick)
    (same.validate a b)
  exact ⟨events,x,y,⟨p,rx,bound,ax⟩,⟨q,ry,bound,ay⟩⟩

#print axioms validation_pair
end Crypto.Kzg.ComputeBlobKzgProof.ARM64
