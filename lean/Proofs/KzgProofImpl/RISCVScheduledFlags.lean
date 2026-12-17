import Proofs.KzgProofImpl.RISCVOuter
namespace Crypto.Kzg.ProofImpl.RISCV64.ScheduledFlags
open Crypto.Kzg.Evaluate.RISCV64.DomainSerial (Flags)

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent Memory)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.Domain.Qualified.RISCV64
set_option maxRecDepth 20000
set_option maxHeartbeats 620000

private theorem core (op : Crypto.AES128CTR.RISCV64.Op) (s : CPU) (p : Addr) :
    Flags p s.mem (op.step s).mem := by
  refine ⟨op.permissions s p,?_⟩
  intro grant
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
    op.permitted_after s (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using grant)

private theorem wrapper (op : Crypto.X25519.Invert.RISCV64.Op) (s : CPU) (p : Addr) :
    Flags p s.mem (op.step s).mem := by
  cases op with
  | core i => exact core i s p
  | shiftRight => exact ⟨rfl,id⟩

private theorem roots (op : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Op) (s : CPU) (p : Addr) :
    Flags p s.mem (op.step s).mem := by
  cases op with
  | core i => exact wrapper i s p
  | shiftLeft => exact ⟨rfl,id⟩

private theorem reversal (op : Crypto.Poly1305.RISCV64.Op) (s : CPU) (p : Addr) :
    Flags p s.mem (op.step s).mem := core (.core op) s p

private theorem phase {α : Type} {step : α → CPU → CPU} {obs : α → CPU → List Access}
    {project : Nat × LeanRV64D.instruction → Option α} {width : α → Nat}
    {P : Addr → Prop} {env : MemorySchedule P} {start : Nat} {m n : Machine}
    {s t : CPU} {es : List (List Access)}
    (stable : ∀ op (u : CPU) p, Flags p u.mem (step op u).mem)
    (path : OpSchedule project width step obs env start m s es n t)
    (p : Addr) (held : ∀ i v, (env.advance i v).cells p = v.mem.cells p) :
    Flags p s.mem t.mem := by
  induction path with
  | nil => exact ⟨rfl,id⟩
  | @cons tick m next final s t op ast es _ _ _ _ ih =>
    exact (Flags.same (held tick s)).trans ((stable op (s.write (env.advance tick s)) p).trans ih)


namespace EvaluateRun
open Crypto.Kzg.Evaluate.RISCV64
variable {base : Addr}
def EndAt (c : Caller base) (env : c.Environment) (events : Events) (out : CPU) (final : Machine) : Prop :=
  ∃ (m : Machine) (mem : Arm64.Memory) (e : Entry c env m mem) (n : Machine) (t : CPU) (es fs : Events),
    events = (preludeTrace c.ctx ++ es) ++ fs ∧ DomainSerial.Through e.call e.ambient es t n ∧
    SailRun c.cpu.pc env.schedule ((preludeTrace c.ctx).length + es.length) n t fs final out ∧
    StateAgrees final out ∧ SystemRegistersAgree c.machine final


theorem anchor {c : Caller base} {env : c.Environment} {events : Events} {out : CPU}
    (h : Execution c env events out) :
    ∃ n, EndAt c env events out n ∧ StateAgrees n out ∧ SystemRegistersAgree c.machine n := by
  obtain ⟨m,mem,e,z,n,t,x,y,eq,a,b,v,w⟩ := h
  exact ⟨n,⟨m,mem,e,z,t,x,y,eq,a,b,v,w⟩,v,w⟩

private theorem local_flags {P : Addr → Prop} {env : MemorySchedule P} {start : Nat}
    {m n : Machine} {s t : CPU} {es : List (List Access)}
    (path : Evaluate.RISCV64.SailRun base env start m s es n t)
    (p : Addr) (held : ∀ i v, (env.advance i v).cells p = v.mem.cells p) :
    Flags p s.mem t.mem := by
  induction path with
  | nil => exact ⟨rfl,id⟩
  | @cons tick m next final s t op ast es r _ _ _ _ _ ih =>
    exact (Flags.same (held tick s)).trans ((wrapper op (s.write (env.advance tick s)) p).trans ih)

theorem flags {c : Caller base} {env : c.Environment} {events : Events} {out : CPU}
    (h : Execution c env events out) (p : Addr)
    (held : ∀ i v, (env.schedule.advance i v).cells p = v.mem.cells p) :
    Flags p c.cpu.mem out.mem := by
  obtain ⟨m,mem,e,_,_,_,_,_,_,child,post,_,_⟩ := h
  have stable (i) (v : CPU) : (e.ambient.schedule.advance i v).cells p = v.mem.cells p :=
    held ((preludeTrace c.ctx).length + i) v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,first,root,second,⟨_,_,_,bit⟩,last,_,_⟩ := child
  exact ((((((local_flags e.run p held).trans (phase wrapper first p stable)).trans
    (phase roots root p stable)).trans (phase wrapper second p stable)).trans
    (phase reversal bit p stable)).trans (phase wrapper last p stable)).trans (local_flags post p held)

end EvaluateRun

namespace QuotientInDomainRun
open Crypto.Kzg.QuotientInDomain.RISCV64
variable {base : Addr}
def EndAt (c : Caller base) (env : c.Environment) (events : Events) (out : CPU) (final : Machine) : Prop :=
  ∃ (m : Machine) (mem : Arm64.Memory) (e : Entry c env m mem) (n : Machine) (t : CPU) (es fs : Events),
    events = (preludeTrace c.ctx ++ es) ++ fs ∧ DomainSerial.Through e.call e.ambient es t n ∧
    SailRun c.cpu.pc env.schedule ((preludeTrace c.ctx).length + es.length) n t fs final out ∧
    StateAgrees final out ∧ SystemRegistersAgree c.machine final


theorem anchor {c : Caller base} {env : c.Environment} {events : Events} {out : CPU}
    (h : Execution c env events out) :
    ∃ n, EndAt c env events out n ∧ StateAgrees n out ∧ SystemRegistersAgree c.machine n := by
  obtain ⟨m,mem,e,z,n,t,x,y,eq,a,b,v,w⟩ := h
  exact ⟨n,⟨m,mem,e,z,t,x,y,eq,a,b,v,w⟩,v,w⟩

private theorem local_flags {P : Addr → Prop} {env : MemorySchedule P} {start : Nat}
    {m n : Machine} {s t : CPU} {es : List (List Access)}
    (path : QuotientInDomain.RISCV64.SailRun base env start m s es n t)
    (p : Addr) (held : ∀ i v, (env.advance i v).cells p = v.mem.cells p) :
    Flags p s.mem t.mem := by
  induction path with
  | nil => exact ⟨rfl,id⟩
  | @cons tick m next final s t op ast es r _ _ _ _ _ ih =>
    exact (Flags.same (held tick s)).trans ((wrapper op (s.write (env.advance tick s)) p).trans ih)

theorem flags {c : Caller base} {env : c.Environment} {events : Events} {out : CPU}
    (h : Execution c env events out) (p : Addr)
    (held : ∀ i v, (env.schedule.advance i v).cells p = v.mem.cells p) :
    Flags p c.cpu.mem out.mem := by
  obtain ⟨m,mem,e,_,_,_,_,_,_,child,post,_,_⟩ := h
  have stable (i) (v : CPU) : (e.ambient.schedule.advance i v).cells p = v.mem.cells p :=
    held ((preludeTrace c.ctx).length + i) v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,first,root,second,⟨_,_,_,bit⟩,last,_,_⟩ := child
  exact ((((((local_flags e.run p held).trans (phase wrapper first p stable)).trans
    (phase roots root p stable)).trans (phase wrapper second p stable)).trans
    (phase reversal bit p stable)).trans (phase wrapper last p stable)).trans (local_flags post p held)

end QuotientInDomainRun

end Crypto.Kzg.ProofImpl.RISCV64.ScheduledFlags
