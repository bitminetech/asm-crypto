import Proofs.KzgProofImpl.RISCVJoined
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

namespace Crypto.Kzg.ProofImpl.RISCV64.Outer
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.Domain.Qualified.RISCV64

private def Keeps {α : Type} (step : α → CPU → CPU) (obs : α → CPU → List Access) :=
  ∀ (sc : BorrowScope) (s : CPU) (op : α), (∀ a ∈ obs op s, CallAccess sc (memoryEvent a)) →
    ∀ p, ¬sc.exclusive p → (step op s).mem.cells p = s.mem.cells p

private theorem wrapper_keeps :
    Keeps Crypto.X25519.Invert.RISCV64.Op.step Crypto.X25519.Invert.RISCV64.Op.accesses := by
  intro sc s op ok p away
  cases op with
  | core i => exact core_frame sc s i ok p away
  | shiftRight => rfl

private theorem roots_keep : Keeps RootsOfUnity.Qualified.RISCV64.Op.step
    RootsOfUnity.Qualified.RISCV64.Op.accesses := by
  intro sc s op ok p away
  cases op with
  | core i => exact wrapper_keeps sc s i ok p away
  | shiftLeft => rfl

private theorem reverse_keeps :
    Keeps Crypto.Poly1305.RISCV64.Op.step Crypto.Poly1305.RISCV64.Op.accesses :=
  fun sc s op ok p away => core_frame sc s (.core op) ok p away

def Permitted (sc : BorrowScope) (es : List (List Access)) :=
  ∀ e ∈ es, ∀ a ∈ e, CallAccess sc (memoryEvent a)

private theorem unchanged {α : Type} {step : α → CPU → CPU} {obs : α → CPU → List Access}
    {project : Nat × LeanRV64D.instruction → Option α} {width : α → Nat}
    {P : Addr → Prop} {env : MemorySchedule P} {start : Nat} {m n : Machine}
    {s t : CPU} {es : List (List Access)} {sc : BorrowScope}
    (stable : Keeps step obs)
    (path : OpSchedule project width step obs env start m s es n t)
    (ok : Permitted sc es) (p : Addr) (held : ∀ i v, (env.advance i v).cells p = v.mem.cells p) (away : ¬sc.exclusive p) :
    t.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @cons tick m next final s t op ast es _ _ _ _ ih =>
    have a := stable sc _ op (ok _ List.mem_cons_self) p away
    have b := (ih (fun e h => ok e (List.mem_cons_of_mem _ h))).trans a
    exact b.trans (held tick s)

private theorem split {sc : BorrowScope} {a b : List (List Access)}
    (h : Permitted sc (a ++ b)) : Permitted sc a ∧ Permitted sc b :=
  ⟨fun e i => h e (List.mem_append_left _ i),fun e i => h e (List.mem_append_right _ i)⟩


open Crypto.Kzg.Domain.Qualified.RISCV64 (Environment Call)

section
open Crypto.Kzg.Evaluate.RISCV64

private theorem Evaluate_frame {base : Addr} {P : Addr → Prop} {env : MemorySchedule P} {start : Nat}
    {m n : Machine} {s t : CPU} {es : List (List Access)} {sc : BorrowScope}
    (path : Evaluate.RISCV64.SailRun base env start m s es n t)
    (ok : Permitted sc es) (p : Addr) (held : ∀ i v, (env.advance i v).cells p = v.mem.cells p)
    (away : ¬sc.exclusive p) : t.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @cons tick m next final s t op ast es r _ _ _ _ _ ih =>
    have a := wrapper_keeps sc _ op (ok _ List.mem_cons_self) p away
    have b := (ih (fun e h => ok e (List.mem_cons_of_mem _ h))).trans a
    exact b.trans (held tick s)

private theorem Evaluate_through {base : Addr} {c : Call base} {env : Environment base c.cpu}
    {es : List (List Access)} {out : CPU} {m : Machine} {sc : BorrowScope}
    (run : Evaluate.RISCV64.DomainSerial.Through c env es out m)
    (ok : Permitted sc es) (p : Addr)
    (held : ∀ i v, (env.schedule.advance i v).cells p = v.mem.cells p)
    (away : ¬sc.exclusive p) : out.mem.cells p = c.cpu.mem.cells p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,first,root,second,⟨_,_,_,bit⟩,last,_,_⟩ := run
  obtain ⟨all,e⟩ := split ok
  obtain ⟨all,d⟩ := split all
  obtain ⟨all,z⟩ := split all
  obtain ⟨a,b⟩ := split all
  exact (unchanged wrapper_keeps last e p held away).trans
    ((unchanged reverse_keeps bit d p held away).trans
      ((unchanged wrapper_keeps second z p held away).trans
        ((unchanged roots_keep root b p held away).trans
          (unchanged wrapper_keeps first a p held away))))

theorem Evaluate_outside {base : Addr} {c : Evaluate.RISCV64.Caller base} {env : c.Environment}
    {es : List (List Access)} {t : CPU}
    (run : Evaluate.RISCV64.Execution c env es t) (ok : Evaluate.RISCV64.Allowed c es) (p : Addr)
    (held : ∀ k v, (env.schedule.advance k v).cells p = v.mem.cells p)
    (away : ¬(Evaluate.RISCV64.sc c.cpu).exclusive p) : t.mem.cells p = c.cpu.mem.cells p := by
  obtain ⟨m,mem,e,_,_,_,_,_,rfl,child,post,_,_⟩ := run
  obtain ⟨q,r⟩ := split (sc := Evaluate.RISCV64.sc c.cpu) ok
  obtain ⟨a,b⟩ := split q
  have inner := Evaluate_through child b p (fun k v => held ((preludeTrace c.ctx).length + k) v) away
  exact (Evaluate_frame post r p held away).trans (inner.trans (Evaluate_frame e.run a p held away))

end

section
open Crypto.Kzg.QuotientInDomain.RISCV64

private theorem QuotientInDomain_frame {base : Addr} {P : Addr → Prop} {env : MemorySchedule P} {start : Nat}
    {m n : Machine} {s t : CPU} {es : List (List Access)} {sc : BorrowScope}
    (path : QuotientInDomain.RISCV64.SailRun base env start m s es n t)
    (ok : Permitted sc es) (p : Addr) (held : ∀ i v, (env.advance i v).cells p = v.mem.cells p)
    (away : ¬sc.exclusive p) : t.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @cons tick m next final s t op ast es r _ _ _ _ _ ih =>
    have a := wrapper_keeps sc _ op (ok _ List.mem_cons_self) p away
    have b := (ih (fun e h => ok e (List.mem_cons_of_mem _ h))).trans a
    exact b.trans (held tick s)

private theorem QuotientInDomain_through {base : Addr} {c : Call base} {env : Environment base c.cpu}
    {es : List (List Access)} {out : CPU} {m : Machine} {sc : BorrowScope}
    (run : QuotientInDomain.RISCV64.DomainSerial.Through c env es out m)
    (ok : Permitted sc es) (p : Addr)
    (held : ∀ i v, (env.schedule.advance i v).cells p = v.mem.cells p)
    (away : ¬sc.exclusive p) : out.mem.cells p = c.cpu.mem.cells p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,first,root,second,⟨_,_,_,bit⟩,last,_,_⟩ := run
  obtain ⟨all,e⟩ := split ok
  obtain ⟨all,d⟩ := split all
  obtain ⟨all,z⟩ := split all
  obtain ⟨a,b⟩ := split all
  exact (unchanged wrapper_keeps last e p held away).trans
    ((unchanged reverse_keeps bit d p held away).trans
      ((unchanged wrapper_keeps second z p held away).trans
        ((unchanged roots_keep root b p held away).trans
          (unchanged wrapper_keeps first a p held away))))

theorem QuotientInDomain_outside {base : Addr} {c : QuotientInDomain.RISCV64.Caller base} {env : c.Environment}
    {es : List (List Access)} {t : CPU}
    (run : QuotientInDomain.RISCV64.Execution c env es t) (ok : QuotientInDomain.RISCV64.Allowed c es) (p : Addr)
    (held : ∀ k v, (env.schedule.advance k v).cells p = v.mem.cells p)
    (away : ¬(QuotientInDomain.RISCV64.sc c.cpu).exclusive p) : t.mem.cells p = c.cpu.mem.cells p := by
  obtain ⟨m,mem,e,_,_,_,_,_,rfl,child,post,_,_⟩ := run
  obtain ⟨q,r⟩ := split (sc := QuotientInDomain.RISCV64.sc c.cpu) ok
  obtain ⟨a,b⟩ := split q
  have inner := QuotientInDomain_through child b p (fun k v => held ((preludeTrace c.ctx).length + k) v) away
  exact (QuotientInDomain_frame post r p held away).trans (inner.trans (QuotientInDomain_frame e.run a p held away))

end

end Crypto.Kzg.ProofImpl.RISCV64.Outer
