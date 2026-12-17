import Proofs.KzgComputeKzgProof.X86DecodePair
set_option autoImplicit false
set_option maxHeartbeats 540000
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
variable {e : Decoding c u} {env : Environment c} {tick : Nat} {es : Trace}
    (run : DecodeRun e env tick es v)

private theorem scalar_bytes (x : Cpu) (p : Address) :
    toLE 32 (Crypto.P256.ModAdd.X86_64.readLimbs x.mem p).value = readBytes (Crypto.X86_64.byteView x.mem) p 32 := by
  rw [← serialized]
  simp only [residue,Crypto.P256.ModAdd.ARM64.readLimbs,Crypto.P256.ModAdd.X86_64.readLimbs,Crypto.X86_64.byteView_read64]

private theorem from_pin {b : Buffers} {z : Vector UInt8 32} {code : BitVec 64}
    {m : Arm64.Memory} {failure : Prop}
    {input bytes : Vector UInt8 32}
    (hz : input = z) (hb : bytes = readBytes m b.scalar.base 32)
    (h : Crypto.Kzg.FrFromBytes.PinnedResult input code bytes failure) :
    (code = 0 ∧ Decoded b z m) ∨
    (code = 10 ∧ ∃ err, bytesToBlsField z = .error err) :=
  by
  subst input bytes
  exact (Crypto.Kzg.ComputeKzgProof.decoded h).imp
    (fun ok => ⟨ok.1,Decoded.of_bytes ok.2.1 ok.2.2⟩) (fun bad => ⟨bad.1,bad.2.2⟩)

include run in
theorem DecodeRun.value :
    (v.regs.get .rax = 0 ∧ Decoded (buffers s size) (inputZ s) (Crypto.X86_64.byteView v.mem)) ∨
    (v.regs.get .rax = 10 ∧ ∃ err, bytesToBlsField (inputZ s) = .error err) := by
  have bytes : toLE 32 (Crypto.P256.ModAdd.X86_64.readLimbs v.mem
      (Crypto.Kzg.FrFromBytes.X86_64.outputRegion u).base).value =
      readBytes (Crypto.X86_64.byteView v.mem) (buffers s size).scalar.base 32 := by
    rw [(decode_regions e.args).2,scalar_bytes]
  exact from_pin (b := buffers s size) (m := (Crypto.X86_64.byteView v.mem)) e.digest bytes
    (Crypto.Kzg.FrFromBytes.X86_64.result_refines_pinned run.run.result).2

include run in
theorem DecodeRun.poly (p : Address) (hp : (buffers s size).poly.Contains p) :
    (Crypto.X86_64.byteView v.mem).cells p = (Crypto.X86_64.byteView u.mem).cells p := by
  apply Crypto.Kzg.FrPow.X86_64.same_cell_of_read
  apply run.keeps p (.inr (.inr (.inl (e.call.ready.poly_inside p hp))))
  rintro (stk|out)
  · exact c.mapping.stackStorage p ⟨decode_inside e.call p stk,e.call.ready.poly_inside p hp⟩
  · rw [(decode_regions e.args).2] at out
    exact e.call.ready.poly_scalar p ⟨hp,out⟩

include run in
theorem DecodeRun.answer (p : Address) (hp : (buffers s size).answer.Contains p) :
    v.mem.read p = u.mem.read p := by
  apply run.keeps p (.inr (.inr (.inr (.inr hp))))
  rintro (stk|out)
  · exact c.mapping.stackAnswer p ⟨decode_inside e.call p stk,hp⟩
  · rw [(decode_regions e.args).2] at out
    exact e.call.ready.answerScratch p ⟨hp,e.call.ready.scalar_inside p out⟩

include run in
theorem DecodeRun.proof_bytes (p : Address) (hp : (buffers s size).output.Contains p) :
    v.mem.read p = u.mem.read p := by
  apply run.keeps p (.inr (.inr (.inr (.inl hp))))
  rintro (stk|out)
  · exact c.mapping.stackOutput p ⟨decode_inside e.call p stk,hp⟩
  · rw [(decode_regions e.args).2] at out
    exact e.call.ready.outputScratch p ⟨hp,e.call.ready.scalar_inside p out⟩

include run in
theorem DecodeRun.outputs (before : OutputSame c u) : OutputSame c v := by
  intro p hit
  exact (hit.elim (run.proof_bytes p) (run.answer p)).trans (before p hit)

#print axioms DecodeRun.value

end Crypto.Kzg.ComputeKzgProof.X86_64
