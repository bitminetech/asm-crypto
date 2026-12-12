import Proofs.Ed25519PublicKey.ARM64QualifiedImageClosure
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)

theorem physicalPaired {profile base} {left right : InitialCall profile base}
    (agrees : SamePublic left.call right.call)
    (envL : BorrowEnvironment (scope profile base left.cpu) (fun _ => True))
    (envR : BorrowEnvironment (scope profile base right.cpu) (fun _ => True)) :
    ∃ outL outR events, Scheduled envL 0 left.cpu events outL ∧ Scheduled envR 0 right.cpu events outR ∧
      (∀ fpcr, Framed envL 0 ⟨left.cpu, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      ∀ fpcr, Framed envR 0 ⟨right.cpu, fpcr⟩ events ⟨outR, fpcr⟩ := by
  obtain ⟨outL, outR, events, pathL, pathR⟩ := composedPaired agrees envL envR
  exact ⟨outL, outR, events, pathL, pathR, pathL.withFPCR, pathR.withFPCR⟩

def specification (profile : Expand.ARM64.LinkProfile) : BorrowedNative where
  State := FramedCPU
  Event := InstructionObservation
  Call := fun base => InitialCall profile base × BitVec 32
  Environment := fun {base} c => BorrowEnvironment (scope profile base c.1.cpu) (fun _ => True)
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope profile base c.1.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result c out := Result c.1.call out.cpu ∧ out.fpcr = c.2
  stepBound := fun _ => bound
  scheduled c env events out :=
    Scheduled env 0 c.1.cpu events out.cpu ∧ Framed env 0 ⟨c.1.cpu, c.2⟩ events out
  costed c env latency events out cost :=
    (Scheduled env 0 c.1.cpu events out.cpu ∧ Framed env 0 ⟨c.1.cpu, c.2⟩ events out) ∧
    cost = (events.map latency).sum
  samePublic a b := SamePublic a.1.call b.1.call

namespace crypto_ed25519_public_key

def requirements (profile : Expand.ARM64.LinkProfile) : Stateless.Requirements :=
  (specification profile).requirements

theorem equal (profile : Expand.ARM64.LinkProfile) : Stateless.Equal (requirements profile) := by
  refine (specification profile).equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, run, result, count, fpcr, owned⟩ := physicalResult c.1 env
    exact ⟨⟨out, c.2⟩, events, ⟨run, fpcr c.2⟩, count, ⟨result, rfl⟩, fun e seen a ha =>
      (List.mem_singleton.mp ha).symm ▸ owned e seen⟩
  · intro base c d envC envD same latency
    obtain ⟨outC, outD, events, pathC, pathD, fpcrC, fpcrD⟩ := physicalPaired same envC envD
    exact ⟨⟨outC, c.2⟩, ⟨outD, d.2⟩, events, (events.map latency).sum,
      ⟨⟨pathC, fpcrC c.2⟩, rfl⟩, ⟨⟨pathD, fpcrD d.2⟩, rfl⟩⟩
  · intro base c env latency events out cost claim
    exact claim.1

end crypto_ed25519_public_key

end Crypto.Ed25519.PublicKey.ARM64.Qualified
