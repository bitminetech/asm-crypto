import Proofs.KzgBlobToPoly.ARMInput
import Proofs.KzgComputeKzgProof.X86DecodeRun
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}



open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.ExtendedCells (serialized)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Kzg (bytesToBlsField)

theorem Decoding.digest (e : Decoding c u) :
    digestAt (Crypto.X86_64.byteView u.mem) (u.regs.get .rdi) = inputZ s := by
  rw [e.args.input]
  have same : digestAt (Crypto.X86_64.byteView u.mem) (buffers s size).encoded.base =
      digestAt (Crypto.X86_64.byteView s.mem) (buffers s size).encoded.base := by
    apply Crypto.Kzg.BlobToPoly.ARM64.digest_same c.mapping.encoded (by change 32 ≤ 32; decide)
    intro p hp
    exact Crypto.Kzg.FrPow.X86_64.same_cell_of_read (e.before.shared p (.inr (.inr (.inl hp))))
  rw [same]
  apply Vector.ext
  intro i hi
  simp only [inputZ,readBytes,Vector.getElem_ofFn,digestAt,AES128GHASH.RV64.octets,
    Vector.getElem_mk,List.getElem_toArray,List.getElem_map,List.getElem_range]
  rfl

def decodeLimit := Crypto.Kzg.FrFromBytes.X86_64.stepBound

variable {t : Cpu} {d : Invocation rom profile base t size}
theorem decode_pair (a : Decoding c u) (b : Decoding d v)
    (env : Environment c) (other : Environment d) (tick : Nat)
    (point : inputZ s = inputZ t)
    (areas : buffers s size = buffers t size) (stack : localStack s = localStack t)
    (link : u.mem.readSize .q (u.regs.get .rsp) = v.mem.readSize .q (v.regs.get .rsp)) :
    ∃ es x y , es.length ≤ decodeLimit ∧
      DecodeRun a env tick es x ∧
      DecodeRun b other tick es y := by
  have same : Crypto.Kzg.FrFromBytes.X86_64.SamePublic a.caller b.caller := by
    refine ⟨a.call.stack.trans (stack.trans b.call.stack.symm),?_,?_,link,a.digest.trans (point.trans b.digest.symm)⟩
    · exact a.args.input.trans ((congrArg (fun z => z.encoded.base) areas).trans b.args.input.symm)
    · exact a.args.output.trans ((congrArg (fun z => z.scalar.base) areas).trans b.args.output.symm)
  obtain ⟨es,x,y,p,q⟩ := Crypto.Kzg.FrFromBytes.X86_64.point_pair a.caller b.caller
    (a.context env tick) (b.context other tick) same
  exact ⟨es,x,y,p.bound,decode_adapt a env tick p,
    decode_adapt b other tick q⟩

#print axioms decode_pair

end Crypto.Kzg.ComputeKzgProof.X86_64
