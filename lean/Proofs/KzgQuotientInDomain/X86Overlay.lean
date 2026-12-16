import Proofs.KzgQuotientInDomain.X86Scope

namespace Crypto.Kzg.QuotientInDomain.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.Domain.Qualified.X86_64 (scope)

set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

private theorem find_subset (xs : List (Val × BitVec 8)) (f : Val → Bool) (p : Val) :
    (xs.filter (fun x => f x.1)).find? (fun x => x.1 == p) =
      if f p then xs.find? (fun x => x.1 == p) else none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : x.1 = p
    · simp [List.filter_cons,List.find?_cons,eq]
      cases k : f p <;> simp [k,List.find?_cons,ih,eq]
    · cases k : f x.1 <;> simp [k,List.filter_cons,List.find?_cons,eq,ih]

noncomputable def overlay (c : Context) (s t : Cpu) : Cpu := by
  classical
  exact {t with mem := ⟨(t.mem.bytes.filter (fun x => decide (c.scope.protected x.1))) ++
    s.mem.bytes.filter (fun x => decide (¬c.scope.protected x.1))⟩}

theorem overlay_in (c : Context) (s t : Cpu) (p : Val) (hp : c.scope.protected p) :
    (overlay c s t).mem.read p = t.mem.read p := by
  classical
  simp only [overlay,Mem.read,List.find?_append,find_subset t.mem.bytes (fun q => decide (c.scope.protected q)) p,
    find_subset s.mem.bytes (fun q => decide (¬c.scope.protected q)) p,hp]
  simp

theorem overlay_out (c : Context) (s t : Cpu) (p : Val) (hp : ¬c.scope.protected p) :
    (overlay c s t).mem.read p = s.mem.read p := by
  classical
  simp only [overlay,Mem.read,List.find?_append,find_subset t.mem.bytes (fun q => decide (c.scope.protected q)) p,
    find_subset s.mem.bytes (fun q => decide (¬c.scope.protected q)) p,hp]
  simp

variable {c : Context} {s t u : Cpu} {m : Mem}

theorem same_cells {x y : Mem} {p : Val} (eq : x.read p = y.read p) :
    (byteView x).cells p = (byteView y).cells p := by
  simp only [byteView,Arm64.Memory.ofFn,eq]

theorem Dispatched.link_stable (h : Dispatched c s)
    (held : KeepsBorrowed c.scope s.mem.read m.read) :
    m.readSize .q (s.regs.get .rsp) = c.resumePC := by
  refine Eq.trans ?_ h.ret
  rw [byteView_read64,byteView_read64]
  apply read64_eq_of_cells
  intro i
  apply same_cells
  apply held
  refine .inr (.inl ?_)
  have a := BatchInverse.Scratch.link h.active.ready.layout.good (by change 8 ≤ 400;decide)
  rw [h.stack]
  exact a.area h.active.ready.layout.good _
    (Crypto.ARM64.Imported.caller_region_contains_offset _ a.valid i.val i.isLt)

end Crypto.Kzg.QuotientInDomain.X86_64
