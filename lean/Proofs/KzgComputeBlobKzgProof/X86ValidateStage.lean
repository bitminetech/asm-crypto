import Proofs.KzgComputeBlobKzgProof.X86ValidateRun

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


structure Validating (c : Invocation rom profile base s size) (v : Cpu) : Prop where
  call : AtCall c v
  args : ValidateArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 75#64
  setup : v.regs.get .rbx = (buffers s size).settings
  blob : v.regs.get .rbp = (buffers s size).input.base
  commitment : v.regs.get .r12 = (buffers s size).encoded.base
  dest : v.regs.get .r14 = (buffers s size).output.base
  poly : v.regs.get .r13 = (buffers s size).poly.base
  same : OutputSame c v

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

def validateLeg (base : Val) (s : Cpu) : Trace := validateTrace base (s.regs.get .rsp - 56#64)

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open EthLib.Cryptography.Kzg (Bytes48)

def readCommitment (s : Cpu) (p : Address) : Bytes48 :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read (p + BitVec.ofNat 64 i.val))

theorem Intact.commitment_eq (h : Intact c u) :
    readCommitment u (buffers s size).encoded.base = commitmentBytes s := by
  unfold commitmentBytes Crypto.ChaCha20.readBytes readCommitment
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have same := h.shared _ (.inr (.inr (.inl (caller_region_contains_offset _ c.mapping.encoded i hi))))
  exact congrArg UInt8.ofBitVec same


theorem Validating.bytes (a : Validating c u) :
    Crypto.BlsG1Uncompress.X86_64.callerEncoded u = Crypto.Kzg.ComputeBlobKzgProof.X86_64.commitmentBytes s := by
  unfold Crypto.BlsG1Uncompress.X86_64.callerEncoded
  rw [a.args.input]
  exact a.intact.commitment_eq

theorem Public.validate (same : Public s t size) (a : Validating c u) (b : Validating d v) :
    Crypto.BlsKeyValidatePoint.X86_64.SamePublic u v :=
  ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
    a.args.input.trans ((congrArg (·.encoded.base) same.areas).trans b.args.input.symm),
    a.args.point.trans ((congrArg (·.point.base) same.areas).trans b.args.point.symm),
    a.link.trans b.link.symm,a.bytes.trans (same.point.trans b.bytes.symm)⟩

theorem validation_pair (same : Public s t size) (a : Validating c u) (b : Validating d v)
    (left : ValidationLoad c) (right : ValidationLoad d)
    (env : Environment c) (alt : Environment d) (tick : Nat)
    : ∃ events x y, ValidateRun left a.call a.args env tick events x ∧
      ValidateRun right b.call b.args alt tick events y := by
  obtain ⟨x,y,events,p,q,bound,rx,ry,ax,ay⟩ := Crypto.KzgValidateG1.X86_64.validation_pair
    (validationCall left a.call a.args) (validationCall right b.call b.args)
    (validationEnv left a.call a.args env tick) (validationEnv right b.call b.args alt tick)
    ⟨rfl,same.validate a b⟩
  exact ⟨events,x,y,⟨p,rx,bound,ax⟩,⟨q,ry,bound,ay⟩⟩

#print axioms validation_pair
end Crypto.Kzg.ComputeBlobKzgProof.X86_64
