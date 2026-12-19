import Proofs.KzgVerifyImpl.X86Block

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyImpl.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

theorem body_checked (fast : Bool) (c : Chunk) :
    checkFragment fast c.body c.ops = true := by
  cases fast <;> cases c <;> decide +kernel

variable {fast : Bool} {base : Val} {ra rb : Authority} {s t : Cpu}

theorem setup_grants (site : Chunk) (r : Authority) (s : Cpu) :
    DataGrants r site.setup s := by
  cases site <;> simp (config := {decide := true}) [Chunk.setup,startKey,startGenerator,startOne,startTwist,startReal,lea,literal,
    DataGrants, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses]

theorem setup_public (site : Chunk) (s t : Cpu) (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    observations site.setup s = observations site.setup t := by
  cases site <;> simp (config := {decide := true}) [Chunk.setup,startKey,startGenerator,startOne,startTwist,startReal,lea,literal,
    observations, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, step, Cpu.stopped, ls, lt, Cpu.setReg, Cpu.setRip, pc]

theorem setup_paired (site : Chunk)
    (ps : s.rip = base + BitVec.ofNat 64 site.start) (pt : t.rip = base + BitVec.ofNat 64 site.start)
    (ls : s.ms = none) (lt : t.ms = none)
    (is : loaded (bytes fast) base s) (it : loaded (bytes fast) base t)
    (es : CodeAuthority (bytes fast) base ra) (et : CodeAuthority (bytes fast) base rb) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) ra s events (execute site.setup s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t events (execute site.setup t) ∧
      events.length = site.setup.length := by
  obtain ⟨a, runS⟩ := wrapper_replay_image (setup_checked fast site) ps is es (setup_grants site ra s)
    (setup_effect base site s ls ps).live
  obtain ⟨b, runT⟩ := wrapper_replay_image (setup_checked fast site) pt it et (setup_grants site rb t)
    (setup_effect base site t lt pt).live
  have same : a = b := by
    rw [replay_observes runS, replay_observes runT, setup_public site s t (ps.trans pt.symm) ls lt]
  exact ⟨a, profile_wrapper_linked runS, same.symm ▸ profile_wrapper_linked runT,
    by rw [replay_observes runS, wrapper_observations_length]⟩

#print axioms body_checked
#print axioms setup_grants
#print axioms setup_public
#print axioms setup_paired

end Crypto.Kzg.VerifyImpl.X86_64
