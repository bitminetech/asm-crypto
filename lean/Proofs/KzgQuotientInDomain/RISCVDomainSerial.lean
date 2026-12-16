import Proofs.KzgDomain.Qualified.RISCVEqual
import Proofs.KzgDomain.Qualified.RISCVFrame

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

namespace Crypto.Kzg.QuotientInDomain.RISCV64.DomainSerial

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

theorem frame {base : Addr} {c : Call base} {env : Environment base c.cpu}
    {es : List (List Access)} {out : CPU}
    (run : Scheduled c env es out) (p : Addr)
    (held : ∀ i v, (env.schedule.advance i v).cells p = v.mem.cells p)
    (away : ¬(scope base c.cpu).exclusive p) :
    out.mem.cells p = c.cpu.mem.cells p := by
  have access := run.safe.2
  cases run with
  | phases first root second bit last =>
    obtain ⟨all,e⟩ := split access
    obtain ⟨all,d⟩ := split all
    obtain ⟨all,z⟩ := split all
    obtain ⟨a,b⟩ := split all
    exact (unchanged wrapper_keeps last.ran e p held away).trans
      ((unchanged reverse_keeps bit.ran d p held away).trans
        ((unchanged wrapper_keeps second.ran z p held away).trans
          ((unchanged roots_keep root.ran b p held away).trans
            (unchanged wrapper_keeps first.ran a p held away))))

end Crypto.Kzg.QuotientInDomain.RISCV64.DomainSerial
