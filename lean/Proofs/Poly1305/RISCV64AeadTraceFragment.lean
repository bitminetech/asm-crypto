import Proofs.Poly1305.RISCV64MacTrace

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access)

/-- The RV64 straight-line observations are fixed by the incoming PC and
the public registers recorded here. The flow check follows operand use through the fragment. -/
structure FragmentTrace (ops : List Op) (pc : Word)
    (inputs : List (Reg × Word)) (trace : List (List Access)) : Prop where
  replay : ∃ s, trace = observations ops s ∧ s.pc = pc ∧
    ∀ pair ∈ inputs, s.reg pair.1 = pair.2

theorem FragmentTrace.of_replay {bytes : List (Array UInt8)} {base pc : Word} {s t : CPU}
    {ops : List Op} {inputs : List (Reg × Word)} {trace : List (List Access)}
    (run : Replay bytes base s ops trace t) (atStart : s.pc = pc)
    (registers : ∀ pair ∈ inputs, s.reg pair.1 = pair.2) :
    FragmentTrace ops pc inputs trace := ⟨s, run.observations_eq, atStart, registers⟩

theorem FragmentTrace.public {ops pc inputs left right}
    (a : FragmentTrace ops pc inputs left) (b : FragmentTrace ops pc inputs right)
    (checked : (publicPath ops (inputs.map Prod.fst)).isSome = true) : left = right := by
  obtain ⟨s, readsA, pcA, regsA⟩ := a.replay
  obtain ⟨t, readsB, pcB, regsB⟩ := b.replay
  obtain ⟨after, flow⟩ := Option.isSome_iff_exists.mp checked
  have same : PublicFlow (inputs.map Prod.fst) s t := ⟨pcA.trans pcB.symm, fun r member => by
    obtain ⟨pair, present, whereFrom⟩ := List.mem_map.mp member
    rw [← whereFrom]
    exact (regsA pair present).trans (regsB pair present).symm⟩
  exact readsA.trans ((public_path flow same).1.trans readsB.symm)

private theorem observations_length (ops : List Op) (s : CPU) :
    (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.length_cons, ih]

theorem FragmentTrace.cost {ops pc inputs trace} (a : FragmentTrace ops pc inputs trace) :
    trace.length = ops.length := by
  obtain ⟨s, eq, _⟩ := a.replay
  exact (congrArg List.length eq).trans (observations_length _ _)

/-- The final instruction may branch on a value omitted from the trace.
Its single fetch is recorded at the PC reached by the checked prefix. -/
structure TerminalTrace (before : List Op) (last : Op) (pc : Word)
    (inputs : List (Reg × Word)) (trace : List (List Access)) : Prop where
  replay : ∃ s, trace = observations (before ++ [last]) s ∧ s.pc = pc ∧
    ∀ pair ∈ inputs, s.reg pair.1 = pair.2

theorem TerminalTrace.of_replay {bytes : List (Array UInt8)} {base pc : Word} {s t : CPU}
    {before : List Op} {last : Op} {inputs : List (Reg × Word)} {trace : List (List Access)}
    (run : Replay bytes base s (before ++ [last]) trace t) (atStart : s.pc = pc)
    (registers : ∀ pair ∈ inputs, s.reg pair.1 = pair.2) :
    TerminalTrace before last pc inputs trace := ⟨s, run.observations_eq, atStart, registers⟩

theorem TerminalTrace.cost {before last pc inputs trace} (a : TerminalTrace before last pc inputs trace) :
    trace.length = before.length + 1 := by
  obtain ⟨s, eq, _⟩ := a.replay
  rw [eq, observations_length, List.length_append]
  rfl

theorem TerminalTrace.public {before last pc inputs left right}
    (a : TerminalTrace before last pc inputs left) (b : TerminalTrace before last pc inputs right)
    (checked : (publicPath before (inputs.map Prod.fst)).isSome = true)
    (fetchOnly : ∀ s, last.accesses s = [.fetch s.pc last.width]) : left = right := by
  obtain ⟨s, readsA, pcA, regsA⟩ := a.replay
  obtain ⟨t, readsB, pcB, regsB⟩ := b.replay
  obtain ⟨after, flow⟩ := Option.isSome_iff_exists.mp checked
  have same : PublicFlow (inputs.map Prod.fst) s t := ⟨pcA.trans pcB.symm, fun r member => by
    obtain ⟨pair, present, whereFrom⟩ := List.mem_map.mp member
    rw [← whereFrom]
    exact (regsA pair present).trans (regsB pair present).symm⟩
  have ⟨head, endPC⟩ := public_path flow same
  rw [readsA, readsB, observations_append, observations_append, head]
  simp only [observations, fetchOnly, endPC.pc]

end Crypto.Poly1305.RISCV64
