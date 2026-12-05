import Proofs.BlsFp6Mul.X86Add
import Proofs.BlsFp6Mul.X86Sub
import Proofs.BlsFp6Mul.X86Nonresidue
import Proofs.BlsFp6Mul.StageAlgebra

namespace Crypto.BlsFp6Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)

inductive ChildTrace (s : Cpu) (a : Authority) : Operation → List Event → Prop where
  | multiply {x y events} :
      (∃ (k : Val) (invoke : BlsFp2Mul.X86_64.Invocation k), invoke.cpu = s ∧
        BlsFp2Mul.X86_64.CallObservation invoke.cpu invoke.authority events) → ChildTrace s a (.multiply x y) events
  | addition {x y trace} :
      BlsFp2Add.X86_64.Boundary s → BlsFp2Add.X86_64.Routes s a trace →
      ChildTrace s a (.add x y) trace.events
  | subtract {x y trace} :
      BlsFp2Sub.X86_64.Boundary s → BlsFp2Sub.X86_64.Routes s a trace →
      ChildTrace s a (.subtract x y) trace.events
  | nonresidue {x trace} :
      BlsFp2MulNr.X86_64.Boundary s → BlsFp2MulNr.X86_64.Route s a trace →
      ChildTrace s a (.nonresidue x) trace.events

structure ChildResult (start s t : Cpu) (a : Authority) (site : Site) (events : List Event) : Prop where
  path : Path start a s events t
  trace : ChildTrace s a site.operation events
  step : Step (layout start) site (byteView s.mem) (byteView t.mem)
  returns : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = (layout start).work
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)

theorem child_execution {base : Val} (c : Invocation base) {s : Cpu} (site : Site)
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s) (go : Located c.cpu s site)
    (can : ∀ a ∈ site.operation.inputs, reduced (read (layout c.cpu) (byteView s.mem) a)) :
    ∃ out events, ChildResult c.cpu s out c.authority site events := by
  rcases site with ⟨i, op⟩
  cases op with
  | multiply a b =>
    obtain ⟨events, path, step, pc, sp, live, saved, trace⟩ :=
      multiply_execution c placed ctx i a b go (can a (by simp [Operation.inputs])) (can b (by simp [Operation.inputs]))
    exact ⟨_, events, path, .multiply trace, step, pc, sp, live, saved⟩
  | add a b =>
    have p := can a (by simp [Operation.inputs])
    have q := can b (by simp [Operation.inputs])
    have bound := (Add.inputs c placed ctx i a b go p q).1
    obtain ⟨trace, route, path, step, pc, sp, live, saved⟩ := Add.execute c placed ctx i a b go p q
    exact ⟨_, trace.events, path, .addition bound route, step, pc, sp, live, saved⟩
  | subtract a b =>
    have p := can a (by simp [Operation.inputs])
    have q := can b (by simp [Operation.inputs])
    have bound := (Sub.inputs c placed ctx i a b go p q).1
    obtain ⟨trace, route, path, step, pc, sp, live, saved⟩ := Sub.execute c placed ctx i a b go p q
    exact ⟨_, trace.events, path, .subtract bound route, step, pc, sp, live, saved⟩
  | nonresidue a =>
    have p := can a (by simp [Operation.inputs])
    have b := (NR.inputs c placed ctx i a go p).1
    obtain ⟨trace, route, path, step, pc, sp, live, saved⟩ := NR.execute c placed ctx i a go p
    exact ⟨_, trace.events, path, .nonresidue b route, step, pc, sp, live, saved⟩

end Crypto.BlsFp6Mul.X86_64
