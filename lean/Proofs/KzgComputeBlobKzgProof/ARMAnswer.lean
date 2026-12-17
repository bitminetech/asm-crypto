import Proofs.KzgComputeBlobKzgProof.ARMStages
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es : Record} {f : Trace} {image : HashImage}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

theorem Destination.finish (a : Destination image c st u)
    (p : Checked image c env fpcr k es v) (h : Conditions image c st) (idle : Idle c v)
    (resume : Resume s u v)
    (pc : v.pc = u.readReg64 .lr)
    (bytes : (readWords v.mem (buffers s size).output.base).bytes =
      Crypto.BlsG1Compress.reference (readPoint u.mem (buffers s size).point.base)) :
    ∃ w, Checked image c env fpcr (k + 8) (es ++ successLeg base s) w ∧
      Restoring image c st w 184 := by
  have after := a.anchor.follow resume
  obtain ⟨w,turn⟩ :=
    mark_success env es.length idle.toIntact after (pc.trans a.link)
  have next := p.step turn.run (by change 1 ≤ 8;decide)
  rw [after.stack] at next
  refine ⟨_,next,turn.intact,
    ⟨turn.resume.stack,turn.resume.live,turn.resume.thread,rfl,turn.resume.fpsr,turn.resume.x18⟩,
    a.vectors.next turn.resume.vectors,turn.pc,.inl rfl,?_,?_⟩
  · rw [a.value,answer,turn.result,if_pos rfl,turn.kept.delivered_eq,delivered,bytes]
  · intro ne
    exact (ne turn.result).elim

#print axioms Destination.finish

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
