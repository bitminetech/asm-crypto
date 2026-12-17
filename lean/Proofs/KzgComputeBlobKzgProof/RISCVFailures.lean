import Proofs.KzgComputeBlobKzgProof.RISCVPhases
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Record}


variable {image : HashImage}

def tinyLeg (base : Addr) (s : CPU) : Trace := tinyTrace base

open Crypto.Kzg.ComputeCells (fields)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {st : TrustedSetup}

theorem Entered.tiny (image : HashImage) (first : Entered c env m u)
    (short : size < required) :
    ∃ new w, Checked image c env (32 + 8) (record (opening s) ++ record (tinyLeg base s)) new w ∧
      Restoring c st w 184 := by
  have past := first.history image
  have pc : u.pc = base + 182#64 := by
    rw [first.site,if_pos short]
  obtain ⟨new,w,turn⟩ :=
    mark_tiny env (record (opening s)).length (env.board.of_system past.system) past.state first.idle.toIntact first.resume pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,turn.intact,turn.resume,turn.pc,.inr (.inl rfl),?_,fun _ => turn.kept.same first.same⟩
  rw [small (setup := st) (blob := source s) (z := commitmentBytes s) short,answer,turn.result]
  rfl

theorem Decision.failed (p : Decision c u) (bad : codeFor s ≠ 0) : Restoring c st u 152 := by
  have status : codeFor s = 10 := by
    have possible (xs : List (Vector UInt8 32)) :
        BlobToPoly.status xs ≠ 0 → BlobToPoly.status xs = 10 := by
      unfold BlobToPoly.status
      split <;> simp
    exact possible _ bad
  refine ⟨p.idle.toIntact,p.resume,?_,.inl rfl,?_,fun _ => p.same⟩
  · rw [p.site,if_neg bad]
  · rw [answer,p.status,if_neg bad,status]
    exact rejected p.fit p.valid bad

def rejectLeg (base : Addr) (s : CPU) := record (rejectTrace base)
def successLeg (base : Addr) (s : CPU) := record (successTrace base)

theorem AcceptedOrRejected.reject (a : AcceptedOrRejected c u)
    (past : Checked image c env k es m u) (bad : pointCode s ≠ 0) :
    ∃ n w, Checked image c env (k + 8) (es ++ rejectLeg base s) n w ∧
      Restoring c st w 216 := by
  have pc := a.site
  rw [if_neg bad] at pc
  obtain ⟨last,w,turn⟩ := mark_reject env es.length
    (env.board.of_system past.system) past.state a.idle.toIntact a.resume pc
  have after := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨last,w,after,turn.intact,turn.resume,turn.pc,.inr (.inr rfl),?_,fun _ => turn.kept.same a.same⟩
  rw [invalid (setup := st) (blob := source s) a.fit (z := commitmentBytes s) bad,answer,turn.result]
  rfl

#print axioms AcceptedOrRejected.reject

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
