import Proofs.Poly1305.X86TraceFragment

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)

structure FragmentTrace (ops : List Instr) (pc : Word) (data : List DataAccess) (trace : List Event) : Prop where
  replay : ∃ s, trace = observations ops s ∧ s.rip = pc ∧
    (execute ops s).ms = none ∧ dataEvents ops s = some data

theorem FragmentTrace.of_replay {bytes : List (Array UInt8)} {base pc : Word} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {data : List DataAccess} {trace : List Event}
    (run : Replay bytes base authority s ops trace t) (atStart : s.rip = pc)
    (live : (execute ops s).ms = none) (accesses : dataEvents ops s = some data) :
    FragmentTrace ops pc data trace := ⟨s, run.observations_eq, atStart, live, accesses⟩

theorem FragmentTrace.public {bytes off ops pc data left right}
    (a : FragmentTrace ops pc data left) (b : FragmentTrace ops pc data right)
    (checked : checkFragment bytes off ops = true) : left = right := by
  obtain ⟨s, readsA, pcA, liveA, dataA⟩ := a.replay
  obtain ⟨t, readsB, pcB, liveB, dataB⟩ := b.replay
  exact readsA.trans ((fragment_public checked (pcA.trans pcB.symm) liveA liveB (dataA.trans dataB.symm)).trans readsB.symm)

private theorem observations_length (ops : List Instr) (s : Cpu) :
    (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.length_cons, ih]

theorem FragmentTrace.cost {ops pc data trace} (a : FragmentTrace ops pc data trace) :
    trace.length = ops.length := by
  obtain ⟨s, eq, _⟩ := a.replay
  exact (congrArg List.length eq).trans (observations_length _ _)

end Crypto.Poly1305.X86_64
