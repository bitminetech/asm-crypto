import Proofs.Ed25519Sign.ARM64RootExecution
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Hash.ARM64 (LinkProfile)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.Reference.SHA512Block (Word)

structure Invocation (profile : LinkProfile) (base : Word) where
  cpu : State
  scope : BorrowScope
  input : RootInput profile base scope cpu

def Invocation.env {profile base} (call : Invocation profile base) :=
  BorrowEnvironment call.scope (fun _ => True)

def Invocation.bound {profile base} (call : Invocation profile base) :=
  workBound call.input.message.bytes.size

structure Result {profile base} (call : Invocation profile base) (out : State) : Prop where
  signature : NativeSignature call.input out
  platform : NativeABIFields call.cpu out

def specification (profile : LinkProfile) : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation profile
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := fun call => call.scope
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := Invocation.bound
  scheduled := fun call env events out => ∀ fpcr, Schedule env 0 ⟨call.cpu, fpcr⟩ events ⟨out, fpcr⟩
  costed := fun call env _ events out units =>
    (∀ fpcr, Schedule env 0 ⟨call.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧ units = events.length ∧ units ≤ call.bound
  samePublic := fun left right => SamePublic left.input right.input

private theorem complete (profile : LinkProfile) : (specification profile).Complete := by
  intro base call env
  have agreement : SamePublic call.input call.input :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, out, _, events, run, _, cap, _, _, value, _, platform, _⟩ :=
    root_pair call.input call.input agreement env env 0
  exact ⟨out, events, run, cap, ⟨value, platform⟩, fun e seen _ access =>
    (List.mem_singleton.mp access).symm ▸ (run 0).accesses e seen⟩

private theorem timing (profile : LinkProfile) : (specification profile).Timing := by
  intro base left right envL envR agreement units
  obtain ⟨_, _, outL, outR, events, runL, runR, cap, _⟩ :=
    root_pair left.input right.input agreement envL envR 0
  have capR : events.length ≤ right.bound := by
    change events.length ≤ workBound right.input.message.bytes.size
    rw [← agreement.count]
    exact cap
  exact ⟨outL, outR, events, events.length, ⟨runL, rfl, cap⟩, ⟨runR, rfl, capR⟩⟩

namespace ed25519_sign

def requirements (profile : LinkProfile) : Stateless.Requirements := (specification profile).requirements

theorem equal (profile : LinkProfile) : Stateless.Equal (requirements profile) :=
  (specification profile).equal (complete profile) (timing profile) (fun _ => ()) (fun h => h.1)

#print axioms equal

end ed25519_sign
end Crypto.Ed25519.Sign.ARM64
