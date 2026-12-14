import Proofs.BlsFp12Frobenius.X86PublicFrame

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem loop_public {base : Val} (c d : Invocation base) (same : SamePublic c.cpu d.cpu)
    {n : Nat} {s t : Cpu} {events other : List Event}
    (a : LoopTrace c n s events) (b : LoopTrace d n t other) : events = other := by
  induction a generalizing t other with
  | capture =>
    cases b
    rw [show Fragment.capture.ops = capture from rfl, capture_public _ c.live, capture_public _ d.live, c.pc, d.pc, same.stack]
  | @iteration i start temp result prior prepared finished fits early ready prep work mul done live prepCount productCount ih =>
    cases b with
    | @iteration j otherStart otherTemp otherResult altPrior altPrepared altFinished otherFits altEarly altReady
        altPrep altWork altMul altDone altLive altPrepCount altProductCount =>
      have before := ih altEarly
      have preparation := prepare_public c d same ⟨i, fits⟩ ready altReady prep altPrep
      have product := product_public c d same ⟨i, fits⟩ mul altMul work.pc altWork.pc
      rw [before, preparation, product, count_pure _ live, count_pure _ altLive, done.pc, altDone.pc]

set_option maxRecDepth 13000 in
theorem transcript_public {base : Val} (c d : Invocation base) (same : SamePublic c.cpu d.cpu)
    {events other : List Event} (a : Transcript c events) (b : Transcript d other) : events = other := by
  obtain ⟨s, prefixA, factsA, runsA, rfl⟩ := a
  obtain ⟨t, prefixB, factsB, runsB, rfl⟩ := b
  have body := loop_public c d same runsA runsB
  rw [body, leave_public _ factsA.live, leave_public _ factsB.live, factsA.pc, factsB.pc,
    factsA.pointers.stack, factsB.pointers.stack, same.temp]

theorem observation_length (ops : List Instr) (s : Cpu) : (observeOps ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change (observeOps tail (step i s)).length + 1 = tail.length + 1
    rw [ih]

set_option maxRecDepth 13000 in
theorem loop_length {base : Val} {c : Invocation base} {n : Nat} {s : Cpu} {events : List Event}
    (a : LoopTrace c n s events) : events.length = 11 + n * (prepareSteps + productSteps + 3) := by
  induction a with
  | capture =>
    rw [observation_length]
    rw [Nat.zero_mul, Nat.add_zero]; rfl
  | iteration _ _ _ _ _ _ _ _ prepCount productCount ih =>
    simp only [List.length_append, observation_length, prepCount, productCount, ih]
    have size : count.length = 3 := rfl
    rw [size, Nat.add_mul]
    omega

def traceCount : Nat := 19 + 6 * (prepareSteps + productSteps + 3)

set_option maxRecDepth 13000 in
theorem transcript_length {base : Val} {c : Invocation base} {events : List Event}
    (a : Transcript c events) : events.length = traceCount := by
  obtain ⟨s, before, _, trace, rfl⟩ := a
  rw [List.length_append, loop_length trace, observation_length]
  have leaveLength : Fragment.leave.ops.length = 8 := rfl
  rw [leaveLength]
  unfold traceCount
  omega

end Crypto.BlsFp12Frobenius.X86_64
