import Proofs.Ed25519Verify.ARM64Serial
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.SHA512Final.ARM64 (MachineState)
open Crypto.Ed25519.Hash.ARM64 (LinkProfile)
open Crypto.HMACSHA256 (BorrowedNative)

structure Invocation (profile : LinkProfile) (base : Address) where
  root : MachineState
  scope : BorrowScope
  text : Region
  input : EntryInput profile base scope root.cpu text

def Invocation.env {profile base} (a : Invocation profile base) :=
  BorrowEnvironment a.scope (fun _ => True)

def Invocation.bound {profile base} (a : Invocation profile base) :=
  instructionBound base a.root.cpu.sp a.input.message.bytes.size

def Invocation.publiclyAgrees {profile base} (a b : Invocation profile base) : Prop :=
  ∃ h : a.text = b.text, SamePublic a.input (h.symm ▸ b.input)

def verifyContract (profile : LinkProfile) : BorrowedNative where
  State := MachineState
  Event := InstructionObservation
  Call := Invocation profile
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope a := a.scope
  accesses event := [observedAccessEvent event]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result a out := Outcome a.scope a.root.cpu out.cpu a.input.spec ∧ out.fpcr = a.root.fpcr
  stepBound := Invocation.bound
  scheduled a env events out := Schedule env 0 a.root events out
  costed a env _ events out units :=
    Schedule env 0 a.root events out ∧ units = events.length ∧ units ≤ a.bound
  samePublic := Invocation.publiclyAgrees

private theorem complete (profile : LinkProfile) : (verifyContract profile).Complete := by
  intro base a env
  have agree : SamePublic a.input a.input := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨u, _, ev, run, _, value, _, bound⟩ :=
    equal a.input a.input agree env env 0 0 a.root.fpcr a.root.fpcr
  exact ⟨⟨u, a.root.fpcr⟩, ev, run, bound, ⟨value, rfl⟩,
    fun e found _ member => (List.mem_singleton.mp member).symm ▸ run.accesses e found⟩

private theorem timing (profile : LinkProfile) : (verifyContract profile).Timing := by
  intro base a b envL envR agree _
  obtain ⟨s, sc, x, c⟩ := a
  obtain ⟨t, tc, y, d⟩ := b
  obtain ⟨hx, pub⟩ := agree
  change x = y at hx
  subst y
  obtain ⟨u, v, ev, runL, runR, _, _, bound⟩ := equal c d pub envL envR 0 0 s.fpcr t.fpcr
  have boundR : ev.length ≤ instructionBound base t.cpu.sp d.message.bytes.size := by
    rw [← pub.caller.stack, ← pub.size]
    exact bound
  exact ⟨⟨u,s.fpcr⟩, ⟨v,t.fpcr⟩, ev, ev.length, ⟨runL,rfl,bound⟩, ⟨runR,rfl,boundR⟩⟩

namespace ed25519_verify

def requirements (profile : LinkProfile) : Stateless.Requirements := (verifyContract profile).requirements

theorem equal (profile : LinkProfile) : Stateless.Equal (requirements profile) :=
  (verifyContract profile).equal (complete profile) (timing profile) (fun _ => ()) (fun h => h.1)

end ed25519_verify
end Crypto.Ed25519.Verify.ARM64
