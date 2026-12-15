import Proofs.BlsKeyCacheFill.RISCVSchedule

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

structure Public (a b : CPU) : Prop where
  pc : a.pc = b.pc
  stack : a.reg 2#5 = b.reg 2#5
  layout : request a = request b
  inputs : SameInputs (request a) a.mem b.mem
  link : a.reg 1#5 = b.reg 1#5

variable {s b : Session} {t u : Position} {x : CPU} {i : Nat} {e : Events}

noncomputable def Session.origin (s : Session) := localCPU s s.first

theorem Session.request_eq (s : Session) : request s.origin = request s.cpu := by
  change Request.read (restrictMem (sc s.cpu) s.cpu.mem) (args s.cpu) = Request.read s.cpu.mem (args s.cpu)
  simp only [Request.read,restricted_read64]

theorem local_key (s : Session) (t : Position) (r : Request) (i : Nat) :
    r.keyAt (localCPU s t).mem i = r.keyAt t.cpu.mem i := by
  change r.keyAt (restrictMem (sc s.cpu) t.cpu.mem) i = _
  simp only [Request.keyAt,readWords,restricted_read64]

theorem local_entry (s : Session) (t : Position) (r : Request) (i : Nat) :
    r.entryAt (localCPU s t).mem i = r.entryAt t.cpu.mem i := by
  change r.entryAt (restrictMem (sc s.cpu) t.cpu.mem) i = _
  simp only [Request.entryAt,readWords,restricted_read64]

theorem Public.local_eq (p : Public s.cpu b.cpu) : Public s.origin b.origin := by
  refine ⟨p.pc,p.stack,s.request_eq.trans (p.layout.trans b.request_eq.symm),?_,p.link⟩
  rw [s.request_eq]
  constructor
  · intro j hj
    rw [Session.origin,Session.origin,local_key,local_key]
    exact p.inputs.keys j hj
  · intro j hj
    rw [Session.origin,Session.origin,local_entry,local_entry]
    exact p.inputs.tags j hj
  · intro j hj
    rw [Session.origin,Session.origin,local_entry,local_entry]
    exact p.inputs.stored j hj

theorem Session.valid (s : Session) : (request s.origin).Valid := s.request_eq.symm ▸ s.res.valid

theorem Session.good (s : Session) : (layoutAt s.origin).Good := stack_good s.cpu s.res.room

theorem Session.apart (s : Session) : Apart (request s.origin) (layoutAt s.origin).area := by
  rw [s.request_eq]
  exact s.res.apart

theorem Session.space (s : Session) (hi : (request s.origin).active i) :
    Space (request s.origin) i (layoutAt s.origin) := ⟨s.valid,hi,s.good,s.apart⟩

theorem Session.held (s : Session) (p : Addr)
    (h : (request s.origin).readable p ∨ (request s.origin).writable p) : (sc s.cpu).protected p := by
  rw [s.request_eq] at h
  exact h.elim (fun a => .inl (.inr (.inr (.inr (.inr a))))) (fun a => .inr (.inr a))

theorem Session.saved (s : Session) (p : Addr) (h : (layoutAt s.origin).savedArea.Contains p) :
    (sc s.cpu).protected p := .inr (.inl (saved_inside s.good p h))

theorem Visible.held (a : Visible s x t) : Held (request s.origin) x.mem (localCPU s t).mem :=
  fun p h => (a.protectedBytes p (s.held p h)).symm

theorem Visible.saved (a : Visible s x t) : Intact (layoutAt s.origin) x.mem (localCPU s t).mem :=
  fun p h => (a.protectedBytes p (s.saved p h)).symm

theorem Visible.transfer (a : Visible s x t) (h : Ready s.cpu.pc s.origin i x) :
    Ready s.cpu.pc s.origin i (localCPU s t) := by
  have r := h.regs
  exact ⟨⟨a.pc.symm.trans h.pc,(a.reg _).symm.trans h.stack,
    ⟨(a.reg _).symm.trans r.keys,(a.reg _).symm.trans r.index,(a.reg _).symm.trans r.bound,
      (a.reg _).symm.trans r.cache⟩,h.cursor.held s.valid a.held,h.small⟩,
      Intact.trans h.saved a.saved⟩

theorem Route.unchanged (path : Route s t e u) {scope : BorrowScope}
    (own : ∀ i ∈ e, ∀ a ∈ i, CallAccess scope (memoryEvent a)) (p : Addr)
    (held : (sc s.cpu).protected p) (away : ¬scope.exclusive p) :
    (localCPU s u).mem.cells p = (localCPU s t).mem.cells p := by
  have eq := path.path.run.frame p held (fun i hi a ha write => away ((own i hi a ha).2.1 p write))
  change (restrictMem (sc s.cpu) u.cpu.mem).cells p = (restrictMem (sc s.cpu) t.cpu.mem).cells p
  simp only [restrictMem,eq]

end Crypto.BlsKeyCacheFill.RISCV64
