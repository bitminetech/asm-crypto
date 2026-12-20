import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptCopy

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Copy
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded decodeAt)
open Crypto.HMACSHA256.X86_64 (copyByte copySteps copyEvents)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.CellChallenge.X86_64 (copy_result CopyResult)

def off (proof : Bool) : Nat := if proof then 650 else 564
def trace (r : PointRow) (base : Val) :=
  copyEvents (base + BitVec.ofNat 64 (off r.proof)) r.source.base (Transcript.dest r).base 48

theorem linked (proof adx : Bool) {p : Placement} (placed : p ∈ Calls.profiles adx) :
    decodeAt decodeChunk (Calls.bytes adx p) (off proof) = some copyByte := by
  have all : (Calls.profiles adx).all (fun q =>
      decide (decodeAt decodeChunk (Calls.bytes adx q) (off proof) = some copyByte)) = true := by
    cases adx <;> cases proof <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p placed)

structure Start (r : PointRow) (adx : Bool) (p : Placement) (base : Val) (a : Authority) (s : Cpu) : Prop where
  profile : p ∈ Calls.profiles adx
  text : CodeAuthority (Calls.bytes adx p) base a
  code : loaded (Calls.bytes adx p) base s
  pc : s.rip = base + BitVec.ofNat 64 (off r.proof)
  live : s.ms = none
  forward : s.flags.df = false
  count : s.regs.get .rcx = 48#64
  src : s.regs.get .rsi = r.source.base
  dst : s.regs.get .rdi = (Transcript.dest r).base
  fetch : ∀ q, DataByte ⟨false, s.rip, 2⟩ q → canonical q = true ∧ a.executable q
  read : ∀ j < 48, canonical (r.source.base + BitVec.ofNat 64 j) = true ∧
    a.readable (r.source.base + BitVec.ofNat 64 j)
  write : ∀ j < 48, canonical ((Transcript.dest r).base + BitVec.ofNat 64 j) = true ∧
    a.writable ((Transcript.dest r).base + BitVec.ofNat 64 j)

theorem Start.run {r : PointRow} {adx : Bool} {p : Placement} {base : Val} {a : Authority} {s : Cpu}
    (h : Start r adx p base a s) (v : r.Valid) :
    let u := copySteps s 49
    LinkedReplay (PointArgs.family (Calls.bytes adx p) base) a s (trace r base) u ∧
    CopyResult .commitment s u ∧ Transcript.Copied r (byteView s.mem) (byteView u.mem) := by
  have sep := Transcript.apart v
  rw [← h.src,← h.dst] at sep
  have small : off r.proof < 2^64 := by cases r.proof <;> decide
  have path := copy_fetched s (linked r.proof adx h.profile) small h.pc h.text h.code h.fetch
    h.live h.forward h.count sep (by rw [h.src];exact h.read) (by rw [h.dst];exact h.write)
  rw [h.pc,h.src,h.dst] at path
  exact ⟨path,copy_result .commitment s h.live h.forward h.count sep,
    copied s v h.live h.forward h.count h.src h.dst⟩

#print axioms linked
#print axioms Start.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Copy
