import Proofs.KzgBlobToPoly.ARMInput
import Proofs.KzgComputeKzgProof.RISCVDecodeRun
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation rom base s size}



open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.ExtendedCells (serialized)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Kzg (bytesToBlsField)

theorem Decoding.digest (e : Decoding c u) :
    digestAt u.mem (u.reg 10#5) = inputZ s := by
  rw [e.args.input]
  have same : digestAt u.mem (buffers s size).encoded.base =
      digestAt s.mem (buffers s size).encoded.base := by
    apply Crypto.Kzg.BlobToPoly.ARM64.digest_same c.mapping.encoded (by change 32 ≤ 32; decide)
    intro p hp
    exact (e.before.shared p (.inr (.inr (.inl hp))))
  rw [same]
  apply Vector.ext
  intro i hi
  simp only [inputZ,readBytes,Vector.getElem_ofFn,digestAt,AES128GHASH.RV64.octets,
    Vector.getElem_mk,List.getElem_toArray,List.getElem_map,List.getElem_range]
  rfl

def decodeLimit := Crypto.Kzg.FrFromBytes.RISCV64.stepBound

variable {t : CPU} {d : Invocation rom base t size}
theorem decode_pair (a : Decoding c u) (b : Decoding d v)
    (env : Environment rom base s size) (other : Environment rom base t size) (tick : Nat)
    {m n : Machine} (board : ScalarBoard m) (state : StateAgrees m u)
    (bd : ScalarBoard n) (initial : StateAgrees n v)
    (point : inputZ s = inputZ t)
    (areas : buffers s size = buffers t size) (stack : localStack s = localStack t)
    (link : u.reg 1#5 = v.reg 1#5) :
    ∃ es x y i j , es.length ≤ decodeLimit ∧
      DecodeRun a env tick board state es i x ∧
      DecodeRun b other tick bd initial es j y := by
  have same : Crypto.Kzg.FrFromBytes.RISCV64.SamePublic a.caller b.caller := by
    refine ⟨a.call.stack.trans (stack.trans b.call.stack.symm),?_,?_,link,a.digest.trans (point.trans b.digest.symm)⟩
    · exact a.args.input.trans ((congrArg (fun z => z.encoded.base) areas).trans b.args.input.symm)
    · exact a.args.output.trans ((congrArg (fun z => z.scalar.base) areas).trans b.args.output.symm)
  obtain ⟨es,x,y,p,q⟩ := Crypto.Kzg.FrFromBytes.RISCV64.point_pair a.caller b.caller
    (a.context env tick board state) (b.context other tick bd initial) same
  exact ⟨es,x.1,y.1,x.2,y.2,p.bound,decode_adapt a env tick board state p,
    decode_adapt b other tick bd initial q⟩

#print axioms decode_pair

end Crypto.Kzg.ComputeKzgProof.RISCV64
