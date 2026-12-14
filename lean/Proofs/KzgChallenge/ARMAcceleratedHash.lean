import Proofs.KzgChallenge.HashDigest
import Proofs.HMACSHA256.ARM64AcceleratedKeySchedule

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Crypto.Kzg.Challenge.ARM64.Accelerated

open Crypto.Baseline Crypto.ARM64.SHA Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (lift_sha_access acceleratedKeySHAEnvironment)
open Crypto.Kzg.FrFromDigest (digestAt)
open EthLib.Cryptography.Kzg (Blob Bytes48)

variable {base : Address} {s t out other : Arm64.State} {blob blob' : Blob} {commitment commitment' : Bytes48}
  {auth auth' : Authority} {events trace : List Event}

structure Hash (base : Address) (s out : Arm64.State) (blob : Blob) (commitment : Bytes48)
    (auth : Authority) (events : List Event) : Prop where
  entry : Crypto.ARM64.SHA.CallerEntry base s (message blob commitment) 131200 auth
  observed : Crypto.ARM64.SHA.ObservedSteps base s out events true
  result : Crypto.ARM64.SHA.NativeResult s out (message blob commitment).bytes
  digest : digestAt out.mem (s.readReg64 .x1) = (Crypto.Reference.sha256 (message blob commitment)).2

theorem execute (entry : Crypto.ARM64.SHA.CallerEntry base s (message blob commitment) 131200 auth) :
    ∃ out events, Hash base s out blob commitment auth events := by
  obtain ⟨after, ⟨trace, run⟩, result⟩ := Crypto.ARM64.SHA.native_observed _ _ _ entry.native
  refine ⟨after, trace, entry, run, result, ?_⟩
  simp only [Crypto.Reference.sha256, Crypto.Reference.digest, if_neg (Nat.not_le.mpr entry.length)]
  exact digest_matches _ _ _ result.digest

theorem same_trace (left : Hash base s out blob commitment auth events)
    (right : Hash base t other blob' commitment' auth' trace)
    (stack : s.sp = t.sp) (source : s.readReg64 .x0 = t.readReg64 .x0)
    (dest : s.readReg64 .x1 = t.readReg64 .x1) (link : s.readReg64 .lr = t.readReg64 .lr) :
    events = trace := by
  have same : Crypto.ARM64.SHA.PublicInputs s t :=
    ⟨stack, source, dest, left.entry.encoded.offset.trans right.entry.encoded.offset.symm, link⟩
  obtain ⟨_, _, ⟨_, l, r⟩, _, _⟩ := Crypto.ARM64.SHA.native_paired left.entry.native right.entry.native
    same (by rw [message_size, message_size])
  exact (left.observed.first_return_unique l).2.trans (right.observed.first_return_unique r).2.symm

theorem schedule (h : Hash base s out blob commitment auth events) {outer : BorrowScope}
    (env : BorrowEnvironment outer (fun _ => True))
    (covered : ∀ p, (Crypto.ARM64.SHA.callMemory base s 131200).scope.protected p → outer.protected p)
    (exclusive : ∀ p, (Crypto.ARM64.SHA.callMemory base s 131200).scope.exclusive p → outer.exclusive p)
    (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn outer.protected s.mem actual.mem) :
    ∃ final, Crypto.ARM64.SHA.runScheduled base (acceleratedKeySHAEnvironment env) events.length tick actual =
      some (final, events) ∧ CPUProjection out = CPUProjection final ∧
      SameCellsOn outer.protected out.mem final.mem ∧ ∀ e ∈ events, CallAccess outer e.report := by
  have within := Crypto.ARM64.SHA.native_directional_trace h.entry h.observed
  have allowed (e : Event) (member : e ∈ events) : CallAccess outer e.report :=
    lift_sha_access (Crypto.ARM64.SHA.directional_call_access h.entry within member) covered exclusive
  have inside : Footprint outer.protected events := by
    intro e member
    have own := allowed e member
    refine ⟨fun i hi => own.1 _ (.inl ⟨i, hi, rfl⟩), ?_⟩
    intro a mem i hi
    cases kind : a.write
    · exact own.1 _ (.inr ⟨a, mem, kind, i, hi, rfl⟩)
    · exact .inr (own.2.1 _ ⟨a, mem, kind, i, hi, rfl⟩)
  obtain ⟨final, ran, state, agrees⟩ := h.observed.run_scheduled inside
    (acceleratedKeySHAEnvironment env) tick actual cpu cells
  exact ⟨final, ran, state, agrees, allowed⟩

#print axioms execute
#print axioms same_trace
#print axioms schedule

end Crypto.Kzg.Challenge.ARM64.Accelerated
