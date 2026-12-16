import Proofs.KzgComputeChallenge.X86Journey

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

def encodeLeg (base : Val) (s : Cpu) : Record := record (encodeTrace base (s.regs.get .rsp - 56#64))

theorem Hashing.next {image : HashImage} {load : HashLoad image c} {k : Nat} {es : Record} {xs : Trace}
    {env : Environment c}
    (a : Hashing c u) (past : Progress c env k es u)
    (run : HashRun load a env es.length xs v) (target : X86.canonical (encodeBase base) = true) :
    ∃ w, Advanced image c env (k + hashBound + 8)
      (es ++ record xs ++ encodeLeg base s) w ∧ Encoding c w := by
  have mid := (past.start image).hash run
  obtain ⟨digest,r,pc,dest,ptr⟩ := resume_hash a run
  obtain ⟨w,turn⟩ := launch_encode env (es ++ record xs).length
    target run.idle a.call.fit r pc ptr dest
  have after := mid.step turn.run (by change 3 ≤ 8;decide)
  rw [r.stack] at after
  exact ⟨w,after,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.kept.digest turn.call digest,a.parsed,a.valid⟩

#print axioms Hashing.next
end Crypto.Kzg.ComputeChallenge.X86_64
