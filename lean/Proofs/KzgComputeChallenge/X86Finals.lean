import Proofs.KzgComputeChallenge.X86EncodeReturn
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k limit : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Record}


variable {image : HashImage}

theorem Entered.tiny (first : Entered c env u)
    (short : size < required) :
    ∃ w, Checked c env (32 + 8) (opening s ++ tinyLeg base s) w ∧
      Restoring c w 169 := by
  have past := first.history
  have pc : u.rip = base + 164#64 := by
    rw [first.site,if_pos short]
  obtain ⟨w,turn⟩ :=
    mark_tiny env (opening s).length first.idle.toIntact first.resume pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,next,turn.intact,turn.resume,turn.pc,.inr (.inl rfl),?_,fun _ => turn.kept.same first.same⟩
  rw [pipeline_eq,if_pos short,answer,turn.result]
  rfl

theorem Decision.failed (p : Decision c u) (bad : codeFor s ≠ 0) : Restoring c u 149 := by
  have status : codeFor s = 10 := by
    have possible (xs : List (Vector UInt8 32)) :
        BlobToPoly.status xs ≠ 0 → BlobToPoly.status xs = 10 := by
      unfold BlobToPoly.status
      split <;> simp
    exact possible _ bad
  refine ⟨p.idle.toIntact,p.resume,?_,.inl rfl,?_,fun _ => p.same⟩
  · rw [p.site,if_neg bad]
  · rw [answer,p.status,if_neg bad,status]
    rw [pipeline_eq,if_neg (Nat.not_lt.mpr p.fit),if_pos bad]

def rejectLeg (base : Val) (s : Cpu) := record (rejectTrace base)
def successLeg (base : Val) (s : Cpu) := record (successTrace base)

theorem AcceptedOrRejected.reject (a : AcceptedOrRejected c u)
    (past : Progress c env k es u) (bad : pointCode s ≠ 0) :
    ∃ w, Progress c env (k + 8) (es ++ rejectLeg base s) w ∧
      Restoring c w 189 := by
  have pc := a.site
  rw [if_neg bad] at pc
  obtain ⟨w,turn⟩ := mark_reject env es.length
    a.idle.toIntact a.resume pc
  have after := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨w,after,turn.intact,turn.resume,turn.pc,.inr (.inr rfl),?_,fun _ => turn.kept.same a.same⟩
  rw [pipeline_eq,if_neg (Nat.not_lt.mpr a.fit),if_neg (not_not.mpr a.parsed),if_pos bad,answer,turn.result]
  rfl

theorem Encoding.next {load : EncodeLoad c} {xs : Trace} (a : Encoding c u)
    (past : Advanced image c env k es u)
    (run : EncodeRun load a env es.length xs v) :
    ∃ w, Advanced image c env (k + encodeBound + 8)
      (es ++ record xs ++ successLeg base s) w ∧ Restoring c w 149 := by
  have mid := past.encode run
  have r := a.resume run
  obtain ⟨w,turn⟩ := mark_success env (es ++ record xs).length
    (a.intact_after run) r (run.result.pc.trans a.link)
  have after := mid.step turn.run (by change 1 ≤ 8;decide)
  exact ⟨w,after,turn.intact,turn.resume,turn.pc,.inl rfl,
    (a.value run).after turn.kept (turn.result.trans run.result.returnStatus.symm)⟩

#print axioms Encoding.next
end Crypto.Kzg.ComputeChallenge.X86_64
