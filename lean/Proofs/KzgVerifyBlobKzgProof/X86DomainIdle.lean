import Proofs.KzgVerifyBlobKzgProof.X86EvalSerial

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Domain.Qualified.X86_64

open Crypto.Baseline X86
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.KzgBitReversal.X86_64 (callScope)
variable {p : Profile} {base : Val} {s t : Cpu} {sc : BorrowScope}
    {env : Crypto.X86_64.Environment sc} {es : List Event} {tick : Nat}

def Stationary (env : Crypto.X86_64.Environment sc) := ∀ tick s, env.memory tick s = s.mem

theorem wrapper_idle {a : Authority} (idle : Stationary env)
    (run : Crypto.X86_64.Linked.LinkedSchedule (family p base) a env tick s es t) :
    Crypto.X86_64.Linked.LinkedReplay (family p base) a s es t := by
  induction run with
  | nil => exact .nil _
  | @step tick s t r i events data live fetch form observed grant _ ih =>
    have h : ({s with mem := env.memory tick s} : Cpu) = s := by rw [idle tick s]
    rw [h] at fetch ih
    exact .step (r := r) live fetch form observed grant ih

theorem roots_idle {a : Authority} (idle : Stationary env)
    (run : RootsOfUnity.Qualified.X86_64.LinkedSchedule base a env tick s es t) :
    RootsOfUnity.Qualified.X86_64.LinkedReplay base a s es t := by
  induction run with
  | nil => exact .nil _
  | @step tick s t i events data live fetch form grant _ ih =>
    have h : ({s with mem := env.memory tick s} : Cpu) = s := by rw [idle tick s]
    rw [h] at fetch ih
    exact .step live fetch form grant ih

theorem reversal_idle {a : Authority} (idle : Stationary env)
    (run : Crypto.KzgBitReversal.X86_64.ScheduledExecution Crypto.KzgBitReversal.x86Instructions base a env tick s es t) :
    ∃ ops, Crypto.KzgBitReversal.X86_64.Replay Crypto.KzgBitReversal.x86Instructions base a s ops es t := by
  induction run with
  | nil => exact ⟨[],.nil _⟩
  | @step tick s t i events data live fetch form observed grant _ ih =>
    have h : ({s with mem := env.memory tick s} : Cpu) = s := by rw [idle tick s]
    rw [h] at fetch ih
    obtain ⟨ops,path⟩ := ih
    exact ⟨_,.step live fetch form observed grant path⟩

structure Parent (c : Call p base) (sc : BorrowScope) : Prop where
  held : ∀ q, (scope p base c.cpu).protected q → sc.protected q
  own : ∀ q, (scope p base c.cpu).exclusive q → sc.exclusive q

variable {c : Call p base}

theorem Parent.grants (h : Parent c sc) {a} (g : ScopedAuthority (scope p base c.cpu) a) :
    ScopedAuthority sc a :=
  ⟨fun q k => h.held q (g.read q k),fun q k => h.own q (g.write q k),fun q k => h.held q (g.exec q k)⟩

theorem Parent.access (h : Parent c sc) {a} (g : CallAccess (scope p base c.cpu) a) :
    CallAccess sc a :=
  ⟨fun q k => h.held q (g.1 q k),fun q k => h.own q (g.2.1 q k),g.2.2⟩

#print axioms wrapper_idle
#print axioms roots_idle
#print axioms reversal_idle
#print axioms Parent.grants
#print axioms Parent.access

end Crypto.Kzg.Domain.Qualified.X86_64
