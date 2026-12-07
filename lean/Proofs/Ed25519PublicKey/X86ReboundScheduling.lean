import Proofs.Ed25519PublicKey.X86ReboundEffects

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess ReadsAgree)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses authorized_event)

private theorem allowedStep {scope authority s i data}
    (rights : ScopedAuthority scope authority) (granted : PermittedAccesses authority s i data) :
    CallAccess scope (ReportedAccess s.rip i data) :=
  authorized_event (event := (s.rip, i, data)) rights (fun p h => (granted.1 p h).2)
    (fun a seen p h => (granted.2 a seen p h).2)

private theorem shaOffsets (windows : Bool) (base : Val) :
    imageBase windows base .sha512 + 80#64 = imageBase windows base .shaInit ∧
    imageBase windows base .sha512 + 176#64 = imageBase windows base .shaUpdate ∧
    imageBase windows base .sha512 + 496#64 = imageBase windows base .shaFinal ∧
    imageBase windows base .sha512 + 784#64 = imageBase windows base .shaBlocks := by
  cases windows <;> simp [imageBase, x86Profile, routineExtent, BitVec.add_assoc] <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem reboundFetch_overlay {windows base routine s m scope}
    (agree : KeepsBorrowed scope s.mem.read m.read)
    (owned : ∀ j < (routineExtent (x86Profile windows) routine).2,
      scope.protected (imageBase windows base routine + BitVec.ofNat 64 j)) :
    routineFetch windows base routine {s with mem := m} = routineFetch windows base routine s := by
  cases routine
  case sha512 =>
    simp only [routineFetch, Crypto.SHA512Blocks.X86_64.Caller.routineFetch,
      Crypto.SHA512Blocks.X86_64.Caller.Routine.address, Crypto.SHA512Blocks.X86_64.Caller.Routine.offset,
      Crypto.SHA512Blocks.X86_64.Caller.Routine.image, BitVec.add_zero]
    apply Crypto.X86_64.FieldReplay.fetch_agrees agree
    intro j fits
    rw [BitVec.add_zero]
    apply owned
    cases windows <;> exact fits
  case shaInit =>
    simp only [routineFetch, Crypto.SHA512Blocks.X86_64.Caller.routineFetch,
      Crypto.SHA512Blocks.X86_64.Caller.Routine.address, Crypto.SHA512Blocks.X86_64.Caller.Routine.offset,
      Crypto.SHA512Blocks.X86_64.Caller.Routine.image]
    apply Crypto.Poly1305.X86_64.fetch_agrees agree
    intro j fits
    change scope.protected (imageBase windows base .sha512 + 80#64 + BitVec.ofNat 64 j)
    rw [(shaOffsets windows base).1]
    apply owned
    cases windows <;> exact fits
  case shaUpdate =>
    simp only [routineFetch, Crypto.SHA512Blocks.X86_64.Caller.routineFetch,
      Crypto.SHA512Blocks.X86_64.Caller.Routine.address, Crypto.SHA512Blocks.X86_64.Caller.Routine.offset,
      Crypto.SHA512Blocks.X86_64.Caller.Routine.image]
    apply Crypto.X86_64.FieldReplay.fetch_agrees agree
    intro j fits
    change scope.protected (imageBase windows base .sha512 + 176#64 + BitVec.ofNat 64 j)
    rw [(shaOffsets windows base).2.1]
    apply owned
    cases windows <;> exact fits
  case shaFinal =>
    simp only [routineFetch, Crypto.SHA512Blocks.X86_64.Caller.routineFetch,
      Crypto.SHA512Blocks.X86_64.Caller.Routine.address, Crypto.SHA512Blocks.X86_64.Caller.Routine.offset,
      Crypto.SHA512Blocks.X86_64.Caller.Routine.image]
    apply Crypto.X86_64.FieldReplay.fetch_agrees agree
    intro j fits
    change scope.protected (imageBase windows base .sha512 + 496#64 + BitVec.ofNat 64 j)
    rw [(shaOffsets windows base).2.2.1]
    apply owned
    cases windows <;> exact fits
  case shaBlocks =>
    simp only [routineFetch, Crypto.SHA512Blocks.X86_64.Caller.routineFetch,
      Crypto.SHA512Blocks.X86_64.Caller.Routine.address, Crypto.SHA512Blocks.X86_64.Caller.Routine.offset,
      Crypto.SHA512Blocks.X86_64.Caller.Routine.image]
    apply Crypto.X86_64.FieldReplay.fetch_agrees agree
    intro j fits
    change scope.protected (imageBase windows base .sha512 + 784#64 + BitVec.ofNat 64 j)
    rw [(shaOffsets windows base).2.2.2]
    apply owned
    cases windows <;> exact fits
  all_goals simp only [routineFetch, Crypto.Ed25519.PublicKey.X86_64.routineFetch]
  all_goals first
    | apply Crypto.X86_64.FieldReplay.fetch_agrees agree
    | apply Crypto.Ed25519.Freeze.X86_64.fetch_agrees agree
    | apply Crypto.Poly1305.X86_64.fetch_agrees agree
    | apply Crypto.X25519.Add.X86_64.fetch_agrees agree
  all_goals
    intro j fits
    apply owned j
    cases windows <;> exact fits

inductive Schedule (windows : Bool) (base : Val) (authority : Authority) {scope : BorrowScope}
    (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : Schedule windows base authority env tick s [] s
  | step {tick s out i data events} (routine : LinkedRoutine) :
    routineFetch windows base routine {s with mem := env.memory tick s} = some i →
    LinkedForm {s with mem := env.memory tick s} i data →
    PermittedAccesses authority s i data →
    ¬DataRace (ReportedAccess s.rip i data) (env.event tick s) →
    Schedule windows base authority env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events out →
    Schedule windows base authority env tick s ((s.rip, i, data) :: events) out

theorem Replay.scheduled {windows base authority s out events scope}
    (path : Replay windows base authority s events out) (rights : ScopedAuthority scope authority)
    (code : ∀ routine j, j < (routineExtent (x86Profile windows) routine).2 →
      scope.protected (imageBase windows base routine + BitVec.ofNat 64 j))
    (env : Environment scope) (tick : Nat) (m : Mem) (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ memory, Schedule windows base authority env tick {s with mem := m} events {out with mem := memory} ∧
      KeepsBorrowed scope out.mem.read memory.read := by
  induction path generalizing tick m with
  | nil => exact ⟨m, .nil _ _, held⟩
  | @step s out i data events routine fetched form granted rest ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before := held.trans (env.keeps tick current)
    have access := allowedStep rights granted
    have reads : ReadsAgree data s.mem incoming := fun p hp => before p (access.1 p (.inr hp))
    obtain ⟨effect, _, serial, actual⟩ := form.effects.2 incoming reads
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [serial]
      exact effect.keeps before
    obtain ⟨final, replay, retained⟩ := ih (tick + 1) _ after
    have decode := (reboundFetch_overlay (routine := routine) before (code routine)).trans fetched
    have safe := borrow_accesses_race_free _ _ _ access (env.permitted tick current)
    refine ⟨final, .step routine decode (form.withMemory incoming) granted safe ?_, retained⟩
    change Schedule windows base authority env (tick + 1) (X86.step i {s with mem := incoming}) events
      {out with mem := final}
    rw [actual]
    exact replay

end Crypto.Ed25519.PublicKey.X86_64.Rebound
