import Proofs.KzgComputeBlobKzgProof.ARMPhases
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es f : Record}


variable {image : HashImage}

theorem scalar_resume (r : Resume s s u) : Resume s (finalOrigin s u) u ∧ VectorFrame image s u :=
  ⟨⟨r.stack,r.live,r.thread,rfl,r.fpsr,r.x18⟩,
   Crypto.Kzg.Challenge.ARM64.vector_registers r.vectors,fun _ => r.vectors⟩

def tinyLeg (base : Word) (s : State) : Trace := tinyTrace base (localStack s)

open Crypto.Kzg.ComputeCells (fields)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {st : TrustedSetup}

theorem Entered.tiny (image : HashImage) (first : Entered c env u) (fpcr : BitVec 32)
    (short : size < required) :
    ∃ w, Checked image c env fpcr (32 + 8) (record (opening s) ++ record (tinyLeg base s)) w ∧
      Restoring image c st w 216 := by
  have past := first.history image fpcr
  have pc : u.pc = base + 212#64 := by
    rw [first.site,if_neg (Nat.not_le.mpr short)]
  obtain ⟨w,turn⟩ :=
    mark_tiny env (record (opening s)).length first.idle.toIntact first.resume pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  rw [first.resume.stack] at next
  refine ⟨_,next,turn.intact,(scalar_resume (image := image) turn.resume).1,(scalar_resume (image := image) turn.resume).2,turn.pc,.inr (.inl rfl),?_,fun _ => turn.kept.same first.same⟩
  rw [small (setup := st) (blob := source s) (z := commitmentBytes s) short,answer,turn.result]
  rfl

theorem Decision.failed (image : HashImage) (p : Decision c u) (bad : codeFor s ≠ 0) : Restoring image c st u 184 := by
  have status : codeFor s = 10 := by
    have possible (xs : List (Vector UInt8 32)) :
        BlobToPoly.status xs ≠ 0 → BlobToPoly.status xs = 10 := by
      unfold BlobToPoly.status
      split <;> simp
    exact possible _ bad
  refine ⟨p.idle.toIntact,(scalar_resume (image := image) p.resume).1,(scalar_resume (image := image) p.resume).2,?_,.inl rfl,?_,fun _ => p.same⟩
  · rw [p.site,if_neg bad]
  · rw [answer,p.status,if_neg bad,status]
    exact rejected p.fit p.valid bad

def rejectLeg (base : Word) (s : State) := record (rejectTrace base (localStack s))
def successLeg (base : Word) (s : State) := record (successTrace base (localStack s))

theorem AcceptedOrRejected.reject (image : HashImage) (a : AcceptedOrRejected c u)
    (past : Checked image c env fpcr k es u) (bad : pointCode s ≠ 0) :
    ∃ w, Checked image c env fpcr (k + 8) (es ++ rejectLeg base s) w ∧
      Restoring image c st w 248 := by
  have pc := a.site
  rw [if_neg bad] at pc
  obtain ⟨w,turn⟩ := mark_reject env es.length
    a.idle.toIntact a.resume pc
  have after := past.step turn.run (by change 1 ≤ 8;decide)
  rw [a.resume.stack] at after
  obtain ⟨r,vectors⟩ := scalar_resume (image := image) turn.resume
  refine ⟨w,after,turn.intact,r,vectors,turn.pc,.inr (.inr rfl),?_,fun _ => turn.kept.same a.same⟩
  rw [invalid (setup := st) (blob := source s) a.fit (z := commitmentBytes s) bad,answer,turn.result]
  rfl

#print axioms AcceptedOrRejected.reject

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
