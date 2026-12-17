import Proofs.KzgComputeBlobKzgProof.RISCVHashKeep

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

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view_mem restricted_read64)

open Crypto.Kzg.ExtendedCells (serialized)
open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.Challenge.RISCV64 (exclusiveRegions)

private theorem scalar_bytes (x : CPU) (p : Address) :
    toLE 32 (Crypto.P256.ModAdd.RISCV64.readLimbs x.mem p).value = readBytes x.mem p 32 := by
  rw [← serialized]
  rfl

theorem resume_hash {image : HashImage} {load : HashLoad image c}
    {env : Environment rom base s size} {m n : Machine} {events : Trace} (a : Hashing c u)
    (run : HashRun (m := m) load a env tick events n v) :
    Decoded (buffers s size) (source s) (commitmentBytes s) v.mem ∧ Resume s s v ∧ v.pc = base + 118#64 ∧
    v.reg 9#5 = (buffers s size).settings ∧
    v.reg 21#5 = (buffers s size).output.base ∧
    v.reg 22#5 = (buffers s size).poly.base ∧
    v.reg 23#5 = (buffers s size).scalar.base := by
  have result := run.result
  refine ⟨?_,a.anchor.after ⟨result.stack.trans a.args.stack,result.fixed _ (.inl rfl),result.fixed _ (.inr rfl)⟩,
    result.pc.trans a.link,(result.saved 2).trans a.setup,
    (result.saved 6).trans a.dest,
    (result.saved 7).trans a.poly,
    (result.saved 8).trans a.scalar⟩
  apply Decoded.of_bytes a.valid
  rw [← scalar_bytes]
  rw [← a.args.result_area]
  have eq := result.value
  simp only [view_mem,readLimbs,restricted_read64] at eq
  exact eq

theorem HashRun.unchanged {image : HashImage} {load : HashLoad image c} {a : Hashing c u}
    {env : Environment rom base s size} {m n : Machine} {events : Trace}
    (run : HashRun (m := m) load a env tick events n v) :
    Parsed (buffers s size) (source s) v.mem ∧ OutputSame c v := by
  constructor
  · refine a.parsed.keep a.call.ready ?_
    intro p hit
    apply run.keeps p (.inr (.inr (.inl (a.call.ready.poly_inside p hit))))
    rintro ⟨r,member,owned⟩
    simp only [exclusiveRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [a.args.result_area] at owned
      exact a.call.ready.poly_scalar p ⟨hit,owned⟩
    · exact a.call.ready.poly_transcript p ⟨hit,a.args.work_inside a.call p owned⟩
    · exact c.mapping.stackStorage p ⟨a.args.inside a.call.parent p owned,a.call.ready.poly_inside p hit⟩
  · intro p hit
    refine (run.keeps p (.inr (.inr (.inr hit))) ?_).trans (a.same p hit)
    rintro ⟨r,member,owned⟩
    simp only [exclusiveRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [a.args.result_area] at owned
      exact a.call.ready.outputScratch p ⟨hit,a.call.ready.scalar_inside p owned⟩
    · exact a.call.ready.outputScratch p ⟨hit,a.call.ready.transcript_inside p (a.args.work_inside a.call p owned)⟩
    · exact c.mapping.stackOutput p ⟨a.args.inside a.call.parent p owned,hit⟩

#print axioms resume_hash
#print axioms HashRun.unchanged

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
