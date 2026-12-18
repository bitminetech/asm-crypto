import Proofs.BlsXmd.Layout
import Proofs.HMACSHA256.ARM64AcceleratedKeySchedule

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Crypto.BlsXmd.ARM64.Accelerated

open Crypto.Baseline Crypto.ARM64.SHA Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (lift_sha_access acceleratedKeySHAEnvironment)


local notation "Address" => BitVec 64

variable {base : Address} {s t out other : Arm64.State} {args otherArgs : ByteArray}
  {auth auth' : Authority} {events trace : List Event}

structure Hash (base : Address) (s out : Arm64.State) (args : ByteArray)
    (auth : Authority) (events : List Event) : Prop where
  entry : Crypto.ARM64.SHA.CallerEntry base s (packet args) (packet args).size auth
  observed : Crypto.ARM64.SHA.ObservedSteps base s out events true
  result : Crypto.ARM64.SHA.NativeResult s out args

theorem execute (entry : Crypto.ARM64.SHA.CallerEntry base s (packet args) (packet args).size auth) :
    ∃ out events, Hash base s out args auth events := by
  obtain ⟨after, ⟨trace, run⟩, result⟩ := Crypto.ARM64.SHA.native_observed _ _ _ entry.native
  exact ⟨after, trace, entry, run, result⟩

theorem same_trace (left : Hash base s out args auth events)
    (right : Hash base t other otherArgs auth' trace)
    (size : args.size = otherArgs.size)
    (stack : s.sp = t.sp) (source : s.readReg64 .x0 = t.readReg64 .x0)
    (dest : s.readReg64 .x1 = t.readReg64 .x1) (link : s.readReg64 .lr = t.readReg64 .lr) :
    events = trace := by
  have same : Crypto.ARM64.SHA.PublicInputs s t :=
    ⟨stack, source, dest, left.entry.encoded.offset.trans right.entry.encoded.offset.symm, link⟩
  obtain ⟨_, _, ⟨_, l, r⟩, _, _⟩ := Crypto.ARM64.SHA.native_paired left.entry.native right.entry.native
    same size
  exact (left.observed.first_return_unique l).2.trans (right.observed.first_return_unique r).2.symm

theorem schedule (h : Hash base s out args auth events) {outer : BorrowScope}
    (env : BorrowEnvironment outer (fun _ => True))
    (covered : ∀ p, (Crypto.ARM64.SHA.callMemory base s (packet args).size).scope.protected p → outer.protected p)
    (exclusive : ∀ p, (Crypto.ARM64.SHA.callMemory base s (packet args).size).scope.exclusive p → outer.exclusive p)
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

end Crypto.BlsXmd.ARM64.Accelerated
