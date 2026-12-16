import Proofs.KzgQuotientInDomain.RISCVDomainSerial

namespace Crypto.Kzg.Evaluate.RISCV64.DomainSerial
open Crypto.Kzg.QuotientInDomain.RISCV64.DomainSerial

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent Memory)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.Domain.Qualified.RISCV64
set_option maxRecDepth 20000
set_option maxHeartbeats 620000

structure Flags (p : Addr) (x y : Arm64.Memory) : Prop where
  perm : y.perm p = x.perm p
  read : x.canRead p 1 = true → y.canRead p 1 = true

theorem Flags.trans {p : Addr} {x y z : Arm64.Memory} (a : Flags p x y) (b : Flags p y z) :
    Flags p x z := ⟨b.perm.trans a.perm,fun k => b.read (a.read k)⟩

theorem Flags.same {p : Addr} {x y : Arm64.Memory} (eq : y.cells p = x.cells p) : Flags p x y := by
  exact ⟨by simp only [Arm64.Memory.perm,eq],by
    simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Arm64.Memory.perm,Arm64.Memory.isLazyFree,eq,imp_self]⟩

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

theorem flags {base : Addr} {c : Call base} {env : Environment base c.cpu}
    {es : List (List Access)} {out : CPU}
    (run : Scheduled c env es out) (p : Addr)
    (held : ∀ i v, (env.schedule.advance i v).cells p = v.mem.cells p) :
    Flags p c.cpu.mem out.mem := by
  cases run with
  | phases first root second bit last =>
    exact ((((phase wrapper first.ran p held).trans (phase roots root.ran p held)).trans
      (phase wrapper second.ran p held)).trans (phase reversal bit.ran p held)).trans (phase wrapper last.ran p held)

end Crypto.Kzg.Evaluate.RISCV64.DomainSerial
