import Proofs.KzgComputeChallenge.ARMJourney

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s t u v : State} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

theorem VectorFrame.next {image : HashImage} (h : VectorFrame image s u)
    (eq : v.vregs = u.vregs) : VectorFrame image s v := by
  refine ⟨?_,fun fast => eq.trans (h.scalar fast)⟩
  intro r lo hi
  simpa only [Arm64.State.readVReg128,eq] using h.kept r lo hi

def encodeLeg (base : Word) (s : State) : Record := record (encodeTrace base (localStack s))

theorem Hashing.next {image : HashImage} {load : HashLoad image c} {k : Nat} {es : Record} {xs : Trace}
    {env : Environment rom base s size} {fpcr : BitVec 32}
    (a : Hashing c u) (past : Progress c env fpcr k es u)
    (run : HashRun load a env fpcr es.length xs v) :
    ∃ w, Advanced image c env fpcr (k + hashBound image base s size + 8)
      (es ++ record xs ++ encodeLeg base s) w ∧ Encoding c w ∧ VectorFrame image s w := by
  have mid := (past.start image).hash run
  obtain ⟨digest,r,pc,dest,ptr,frame⟩ := resume_hash a run
  obtain ⟨w,turn⟩ := launch_encode env (es ++ record xs).length
    run.idle a.call.fit r pc ptr dest
  have after := mid.step turn.run (by change 3 ≤ 8;decide)
  rw [r.stack] at after
  exact ⟨w,after,⟨turn.call,turn.args,turn.intact,
    ⟨turn.anchor.thread,rfl,turn.anchor.fpsr,turn.anchor.x18⟩,turn.link,turn.kept.digest turn.call digest,
    a.parsed,a.valid⟩,frame.next turn.anchor.vectors⟩

#print axioms Hashing.next
end Crypto.Kzg.ComputeChallenge.ARM64
