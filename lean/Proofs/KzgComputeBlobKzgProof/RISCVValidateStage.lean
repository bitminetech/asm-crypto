import Proofs.KzgComputeBlobKzgProof.RISCVValidateRun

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

structure Validating (c : Invocation rom base s size) (v : CPU) : Prop where
  call : AtCall c v
  args : ValidateArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 72#64
  setup : v.reg 9#5 = (buffers s size).settings
  scalar : v.reg 23#5 = (buffers s size).scalar.base
  blob : v.reg 18#5 = (buffers s size).input.base
  commitment : v.reg 19#5 = (buffers s size).encoded.base
  dest : v.reg 21#5 = (buffers s size).output.base
  poly : v.reg 22#5 = (buffers s size).poly.base
  same : OutputSame c v

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

def validateLeg (base : Addr) (s : CPU) : Trace := validateTrace base

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open EthLib.Cryptography.Kzg (Bytes48)

def readCommitment (s : CPU) (p : Address) : Bytes48 :=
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
    Crypto.BlsG1Uncompress.RISCV64.callerBytes u = Crypto.Kzg.ComputeBlobKzgProof.RISCV64.commitmentBytes s := by
  unfold Crypto.BlsG1Uncompress.RISCV64.callerBytes
  rw [a.args.input]
  exact a.intact.commitment_eq

theorem Public.validate (same : Public s t size) (a : Validating c u) (b : Validating d v) :
    Crypto.BlsG1Uncompress.RISCV64.SamePublic u v :=
  ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
    a.args.input.trans ((congrArg (·.encoded.base) same.areas).trans b.args.input.symm),
    a.args.point.trans ((congrArg (·.point.base) same.areas).trans b.args.point.symm),
    a.link.trans b.link.symm,a.bytes.trans (same.point.trans b.bytes.symm)⟩

theorem validation_pair (same : Public s t size) (a : Validating c u) (b : Validating d v)
    (left : ValidationLoad c) (right : ValidationLoad d)
    (env : Environment rom base s size) (alt : Environment rom base t size) (tick : Nat)
    {m n : Machine} (bm : ScalarBoard m) (bn : ScalarBoard n) (am : StateAgrees m u) (an : StateAgrees n v) :
    ∃ events f g x y, ValidateRun (m := m) left a.call a.args env tick events f x ∧
      ValidateRun (m := n) right b.call b.args alt tick events g y := by
  obtain ⟨events,f,g,x,y,bound,p,q⟩ := Crypto.KzgValidateG1.RISCV64.retire_pair
    (envS := (validationEnv left a.call a.args env tick).schedule)
    (envT := (validationEnv right b.call b.args alt tick).schedule)
    a.args.pc b.args.pc (validation_resources left a.call a.args env)
    (validation_resources right b.call b.args alt) (same.validate a b) bm bn am an
  exact ⟨events,f,g,x,y,⟨p,bound⟩,⟨q,bound⟩⟩

#print axioms validation_pair
end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
