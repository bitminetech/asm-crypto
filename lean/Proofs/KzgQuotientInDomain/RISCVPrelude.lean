import Proofs.KzgQuotientInDomain.RISCVSeed

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)

open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.RISCV64 (call_effect)

variable {c d : Context} {s t u v : CPU}

theorem Public.domain_eq (same : Public c d) : c.domain = d.domain := by
  rw [Context.domain,Context.domain,same.base]

theorem Public.resume_eq (same : Public c d) : c.resumePC = d.resumePC := by
  rw [Context.resumePC,Context.resumePC,same.base]

theorem jump_public (same : Public c d) (a : Initialized c.entry s) (b : Initialized d.entry t) :
    jumpEvents c s = jumpEvents d t := by
  have pc : s.pc = t.pc := by
    have eq : c.entry.pc = d.entry.pc := same.base
    rw [a.pc,b.pc,eq]

  change [[Access.fetch s.pc 4]] = [[Access.fetch t.pc 4]]
  rw [pc]

theorem prelude_public (same : Public c d) (h : Ready c c.entry) (g : Ready d d.entry)
    (ls : Live c.entry) (lt : Live d.entry) :
    preludeTrace c = preludeTrace d ∧ (preludeTrace c).length ≤ 25 := by
  obtain ⟨eq,count⟩ := entry_public same h g ls lt
  unfold preludeTrace
  refine ⟨by rw [eq,jump_public same (h.reserve ls).2.1 (g.reserve lt).2.1],?_⟩
  rw [List.length_append]
  exact Nat.add_le_add count (show (jumpEvents c (reserved c.entry)).length ≤ 1 from Nat.le_refl _)

theorem seed_public (same : Public c d) (a : ReturnedDomain c s) (b : ReturnedDomain d t) :
    seedEvents s = seedEvents t ∧ (seedEvents s).length = 1 := by
  have pc : s.pc = t.pc := a.pc.trans (same.resume_eq.trans b.pc.symm)
  unfold seedEvents
  rw [start_bytes]
  refine ⟨?_,rfl⟩

  change [[Access.fetch s.pc 2]] = [[Access.fetch t.pc 2]]
  rw [pc]

end Crypto.Kzg.QuotientInDomain.RISCV64
