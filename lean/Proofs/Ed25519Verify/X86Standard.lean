import Proofs.Ed25519Verify.X86Equal
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.Sign.X86_64 (LinkProfile)
open Crypto.X86_64 (Event Environment ReportedAccess)
open Native (Schedule platformState)

structure Invocation (profile : LinkProfile) (base : Val) where
  root : Cpu
  scope : BorrowScope
  input : EntryInput profile base scope root

def Invocation.publiclyAgrees {profile base} (a b : Invocation profile base) : Prop :=
  ∃ h : a.scope = b.scope, SamePublic a.input (h.symm ▸ b.input)

structure VerificationOutcome {profile base} (a : Invocation profile base) (out : Cpu) : Prop where
  returned : Returned a.root out (expected a.input).status.toBitVec
  flag : out.mem.readSize .q (a.root.regs.get .rcx) = flagWord a.root (expected a.input)
  platform : platformState out = platformState a.root
  frame : ∀ p, a.scope.protected p → ¬(flagRegion a.root).Contains p → ¬(frame a.root).Contains p →
    out.mem.read p = a.root.mem.read p

def verifyContract (profile : LinkProfile) : Crypto.HMACSHA256.BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation profile
  Environment := fun a => Environment a.scope
  Profile := fun _ => Unit
  scope a := a.scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := VerificationOutcome
  stepBound a := instructionBound a.input.message.bytes.size
  scheduled a env events out := Schedule env 0 a.root events out
  costed a env _ events out units := Schedule env 0 a.root events out ∧ units = events.length ∧
    units ≤ instructionBound a.input.message.bytes.size
  samePublic := Invocation.publiclyAgrees

private theorem complete (profile : LinkProfile) : (verifyContract profile).Complete := by
  intro base a env
  have agree : SamePublic a.input a.input := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨u, _, ev, run, _, ret, _, flag, _, platform, _, frame, _, bound⟩ :=
    equal a.input a.input agree env env
  exact ⟨u, ev, run, bound, ⟨ret, flag, platform, frame⟩,
    fun e found _ member => (List.mem_singleton.mp member).symm ▸ run.accesses e found⟩

private theorem timing (profile : LinkProfile) : (verifyContract profile).Timing := by
  intro base a b envL envR agree _
  obtain ⟨s, sc, c⟩ := a
  obtain ⟨t, tc, d⟩ := b
  obtain ⟨h, pub⟩ := agree
  change sc = tc at h
  subst tc
  obtain ⟨u, v, ev, runL, runR, _, _, _, _, _, _, _, _, bound⟩ := equal c d pub envL envR
  have boundR : ev.length ≤ instructionBound d.message.bytes.size := pub.messageSize ▸ bound
  exact ⟨u, v, ev, ev.length, ⟨runL,rfl,bound⟩, ⟨runR,rfl,boundR⟩⟩

namespace ed25519_verify

def requirements (profile : LinkProfile) : Stateless.Requirements := (verifyContract profile).requirements

theorem equal (profile : LinkProfile) : Stateless.Equal (requirements profile) :=
  (verifyContract profile).equal (complete profile) (timing profile) (fun _ => ()) (fun h => h.1)

end ed25519_verify
end Crypto.Ed25519.Verify.X86_64
