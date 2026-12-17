import Proofs.KzgComputeBlobKzgProof.X86HashKeep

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

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

open Crypto.Kzg.ExtendedCells (serialized)
open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.Challenge.X86_64 (exclusiveRegions)

private theorem scalar_bytes (x : Cpu) (p : Address) :
    toLE 32 (Crypto.P256.ModAdd.X86_64.readLimbs x.mem p).value = readBytes (Crypto.X86_64.byteView x.mem) p 32 := by
  rw [← serialized]
  simp only [residue,Crypto.P256.ModAdd.ARM64.readLimbs,Crypto.P256.ModAdd.X86_64.readLimbs,Crypto.X86_64.byteView_read64]

theorem resume_hash {image : HashImage} {load : HashLoad image c}
    {env : Environment c}  {events : Trace} (a : Hashing c u)
    (run : HashRun load a env tick events v) :
    Decoded (buffers s size) (source s) (commitmentBytes s) (Crypto.X86_64.byteView v.mem) ∧ Resume s s v ∧ v.rip = base + 138#64 ∧
    v.regs.get .rbx = (buffers s size).settings ∧
    v.regs.get .r14 = (buffers s size).output.base ∧
    v.regs.get .r13 = (buffers s size).poly.base := by
  have result := run.result
  have sp : v.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [result.stack]
    change u.regs.get .rsp + 8#64 = _
    rw [a.args.stack,localStack]
    bv_kernel
  refine ⟨?_,a.anchor.after ⟨sp,result.live,congrArg Prod.fst result.platform⟩,
    result.returned.trans a.link,(result.saved 0).trans a.setup,
    (result.saved 4).trans a.dest,
    (result.saved 3).trans a.poly⟩
  apply Decoded.of_bytes a.valid
  rw [← scalar_bytes]
  rw [← a.args.result_area]
  exact result.value

theorem HashRun.unchanged {image : HashImage} {load : HashLoad image c} {a : Hashing c u}
    {env : Environment c}  {events : Trace}
    (run : HashRun load a env tick events v) :
    Parsed (buffers s size) (source s) (Crypto.X86_64.byteView v.mem) ∧ OutputSame c v := by
  constructor
  · refine a.parsed.keep a.call.ready ?_
    intro p hit
    apply Crypto.Kzg.FrPow.X86_64.same_cell_of_read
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

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
