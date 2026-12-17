import Proofs.KzgComputeBlobKzgProof.X86HashPair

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

open Crypto.Kzg.Challenge.X86_64 (exclusiveRegions)

theorem HashRun.idle {image : HashImage} {load : HashLoad image c} {a : Hashing c u}
    {env : Environment c}  {events : Trace}
    (run : HashRun load a env tick events v) : Idle c v := by
  have route := a.args.delegate a.call load.covered
  refine ⟨⟨?_,?_⟩⟩
  · intro p hit
    exact (run.keeps p (.inl hit) (fun owned =>
      c.mapping.apart p hit (route.exclusive p owned))).trans (a.intact.shared p hit)
  · intro p hit
    have localHit := saves_inside c p hit
    have st := c.local_inside p localHit
    refine (run.keeps p (.inr (.inl st)) ?_).trans (a.intact.saved p hit)
    rintro ⟨r,member,owned⟩
    simp only [exclusiveRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [a.args.result_area] at owned
      exact c.mapping.stackStorage p ⟨st,a.call.ready.scalar_inside p owned⟩
    · exact c.mapping.stackStorage p ⟨st,a.call.ready.transcript_inside p (a.args.work_inside a.call p owned)⟩
    · exact a.args.separate a.call.parent p ⟨owned,localHit⟩

#print axioms HashRun.idle
end Crypto.Kzg.ComputeBlobKzgProof.X86_64
