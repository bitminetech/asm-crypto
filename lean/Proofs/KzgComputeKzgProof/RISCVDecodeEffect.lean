import Proofs.KzgComputeKzgProof.RISCVDecodePair
set_option autoImplicit false
set_option maxHeartbeats 540000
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
variable {e : Decoding c u} {env : Environment rom base s size} {tick : Nat} {es : Trace} {m last : Machine}
    {board : ScalarBoard m} {state : StateAgrees m u}
    (run : DecodeRun e env tick board state es last v)

private theorem scalar_bytes (x : CPU) (p : Address) :
    toLE 32 (Crypto.P256.ModAdd.RISCV64.readLimbs x.mem p).value = readBytes x.mem p 32 := by
  rw [← serialized]
  rfl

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
    (v.reg 10#5 = 0 ∧ Decoded (buffers s size) (inputZ s) v.mem) ∨
    (v.reg 10#5 = 10 ∧ ∃ err, bytesToBlsField (inputZ s) = .error err) := by
  have bytes : toLE 32 (Crypto.P256.ModAdd.RISCV64.readLimbs v.mem
      (Crypto.Kzg.FrFromBytes.RISCV64.outputRegion u).base).value =
      readBytes v.mem (buffers s size).scalar.base 32 := by
    rw [(decode_regions e.args).2,scalar_bytes]
  exact from_pin (b := buffers s size) (m := v.mem) e.digest bytes
    (Crypto.Kzg.FrFromBytes.RISCV64.result_refines_pinned run.run.result).2

include run in
theorem DecodeRun.poly (p : Address) (hp : (buffers s size).poly.Contains p) :
    v.mem.cells p = u.mem.cells p := by
  apply run.keeps p (.inr (.inr (.inl (e.call.ready.poly_inside p hp))))
  rintro (out|stk)
  · rw [(decode_regions e.args).2] at out
    exact e.call.ready.poly_scalar p ⟨hp,out⟩
  · exact c.mapping.stackStorage p ⟨decode_inside e.call p stk,e.call.ready.poly_inside p hp⟩

include run in
theorem DecodeRun.answer (p : Address) (hp : (buffers s size).answer.Contains p) :
    v.mem.cells p = u.mem.cells p := by
  apply run.keeps p (.inr (.inr (.inr (.inr hp))))
  rintro (out|stk)
  · rw [(decode_regions e.args).2] at out
    exact e.call.ready.answerScratch p ⟨hp,e.call.ready.scalar_inside p out⟩
  · exact c.mapping.stackAnswer p ⟨decode_inside e.call p stk,hp⟩

include run in
theorem DecodeRun.proof_bytes (p : Address) (hp : (buffers s size).output.Contains p) :
    v.mem.cells p = u.mem.cells p := by
  apply run.keeps p (.inr (.inr (.inr (.inl hp))))
  rintro (out|stk)
  · rw [(decode_regions e.args).2] at out
    exact e.call.ready.outputScratch p ⟨hp,e.call.ready.scalar_inside p out⟩
  · exact c.mapping.stackOutput p ⟨decode_inside e.call p stk,hp⟩

include run in
theorem DecodeRun.outputs (before : OutputSame c u) : OutputSame c v := by
  intro p hit
  exact (hit.elim (run.proof_bytes p) (run.answer p)).trans (before p hit)

#print axioms DecodeRun.value

end Crypto.Kzg.ComputeKzgProof.RISCV64
