import Proofs.KzgComputeBlobKzgProof.X86Phases
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k limit : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Record}


variable {image : HashImage}

def tinyLeg (base : Val) (s : Cpu) : Trace := tinyTrace base

open Crypto.Kzg.ComputeCells (fields)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {st : TrustedSetup}

theorem Entered.tiny (image : HashImage) (first : Entered c env u)
    (short : size < required) :
    ∃ w, Checked image c env (32 + 8) (record (opening s) ++ record (tinyLeg base s)) w ∧
      Restoring c st w 217 := by
  have past := first.history image
  have pc : u.rip = base + 212#64 := by
    rw [first.site,if_pos short]
  obtain ⟨w,turn⟩ :=
    mark_tiny env (record (opening s)).length first.idle.toIntact first.resume pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,next,turn.intact,turn.resume,turn.pc,.inr (.inl rfl),?_,fun _ => turn.kept.same first.same⟩
  rw [small (setup := st) (blob := source s) (z := commitmentBytes s) short,answer,turn.result]
  rfl

theorem Decision.failed (p : Decision c u) (bad : codeFor s ≠ 0) : Restoring c st u 197 := by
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

def rejectLeg (base : Val) (s : Cpu) := record (rejectTrace base)
def successLeg (base : Val) (s : Cpu) := record (successTrace base)

theorem AcceptedOrRejected.reject (a : AcceptedOrRejected c u)
    (past : Checked image c env k es u) (bad : pointCode s ≠ 0) :
    ∃ w, Checked image c env (k + 8) (es ++ rejectLeg base s) w ∧
      Restoring c st w 237 := by
  have pc := a.site
  rw [if_neg bad] at pc
  obtain ⟨w,turn⟩ := mark_reject env es.length
    a.idle.toIntact a.resume pc
  have after := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨w,after,turn.intact,turn.resume,turn.pc,.inr (.inr rfl),?_,fun _ => turn.kept.same a.same⟩
  rw [invalid (setup := st) (blob := source s) a.fit (z := commitmentBytes s) bad,answer,turn.result]
  rfl

#print axioms AcceptedOrRejected.reject

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
