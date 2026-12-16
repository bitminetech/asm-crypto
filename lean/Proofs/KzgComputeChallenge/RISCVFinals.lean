import Proofs.KzgComputeChallenge.RISCVEncodeReturn
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Record}


variable {image : HashImage}

theorem Entered.tiny (first : Entered c env m u)
    (short : size < required) :
    ∃ new w, Checked c env (32 + 8) (opening s ++ tinyLeg base s) new w ∧
      Restoring c w 182 := by
  have past := first.history
  have pc : u.pc = base + 180#64 := by
    rw [first.site,if_pos short]
  obtain ⟨new,w,turn⟩ :=
    mark_tiny env (opening s).length (env.board.of_system past.system) past.state first.idle.toIntact first.resume pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,turn.intact,turn.resume,turn.pc,.inr (.inl rfl),?_,fun _ => turn.kept.same first.same⟩
  rw [pipeline_eq,if_pos short,answer,turn.result]
  rfl

theorem Decision.failed (p : Decision c u) (bad : codeFor s ≠ 0) : Restoring c u 150 := by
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

def rejectLeg (base : Addr) (s : CPU) := record (rejectTrace base)
def successLeg (base : Addr) (s : CPU) := record (successTrace base)

theorem AcceptedOrRejected.reject (a : AcceptedOrRejected c u)
    (past : Progress c env k es m u) (bad : pointCode s ≠ 0) :
    ∃ n w, Progress c env (k + 8) (es ++ rejectLeg base s) n w ∧
      Restoring c w 214 := by
  have pc := a.site
  rw [if_neg bad] at pc
  obtain ⟨last,w,turn⟩ := mark_reject env es.length
    (env.board.of_system past.system) past.state a.idle.toIntact a.resume pc
  have after := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨last,w,after,turn.intact,turn.resume,turn.pc,.inr (.inr rfl),?_,fun _ => turn.kept.same a.same⟩
  rw [pipeline_eq,if_neg (Nat.not_lt.mpr a.fit),if_neg (not_not.mpr a.parsed),if_pos bad,answer,turn.result]
  rfl

theorem Encoding.next {load : EncodeLoad c} {xs : Trace} (a : Encoding c u)
    (past : Advanced image c env k es m u)
    (run : EncodeRun (m := m) load a env es.length xs n v) :
    ∃ last w, Advanced image c env (k + encodeBound + 8)
      (es ++ record xs ++ successLeg base s) last w ∧ Restoring c w 150 := by
  have mid := past.encode run
  have r := a.resume run
  obtain ⟨last,w,turn⟩ := mark_success env (es ++ record xs).length
    (env.board.of_system mid.system) mid.state (a.intact_after run) r (run.result.pc.trans a.link)
  have after := mid.step turn.run (by change 1 ≤ 8;decide)
  exact ⟨last,w,after,turn.intact,turn.resume,turn.pc,.inl rfl,
    (a.value run).after turn.kept (turn.result.trans run.result.returnStatus.symm)⟩

#print axioms Encoding.next
end Crypto.Kzg.ComputeChallenge.RISCV64
