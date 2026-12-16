import Proofs.KzgEvaluate.RISCVEntry

namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.Domain.Qualified.RISCV64 (scope)

set_option maxRecDepth 22000
set_option maxHeartbeats 600000


open Crypto.Kzg.Domain.Qualified.RISCV64 (frame table fixedRegion constants)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)
variable {base : Addr} {c : Caller base} {env : c.Environment} {m : Machine} {mem : Arm64.Memory}


structure Visit (e : Entry c env m mem) (es : Events) (t : CPU) : Prop where
  run : Domain.Qualified.RISCV64.Scheduled e.call e.ambient es t

variable {e : Entry c env m mem} {es : Events} {t s : CPU}

theorem Visit.allowed (v : Visit e es t) : Allowed c es := by
  intro i hi a ha
  have access := v.run.safe.2 i hi a ha
  exact ⟨fun p h => c.cover p (access.1 p h),fun p h => c.own p (access.2.1 p h),access.2.2⟩

theorem Entry.preserves (e : Entry c env m mem) (p : Addr) (h : (sc c.cpu).protected p) (i : Nat) (s : CPU) :
    (e.ambient.schedule.advance i s).cells p = s.mem.cells p :=
  (env.schedule.preserves ((preludeTrace c.ctx).length + i) s p h).symm

theorem Visit.shared (v : Visit e es t) (p : Addr) (hp : (sc c.cpu).shared p) :
    t.mem.cells p = c.cpu.mem.cells p := by
  have no : ¬(scope c.ctx.domain (callee c.ctx)).exclusive p :=
    fun hit => c.separate p (c.own p hit) hp
  exact (QuotientInDomain.RISCV64.DomainSerial.frame v.run p (e.preserves p (.inl hp)) no).trans (e.shared p hp)

theorem Visit.flags (v : Visit e es t) (p : Addr) (hp : (sc c.cpu).exclusive p) :
    DomainSerial.Flags p (callee c.ctx).mem t.mem :=
  (DomainSerial.Flags.same (e.owned p hp)).trans (DomainSerial.flags v.run p (e.preserves p (.inr hp)))

noncomputable def overlay (c : Caller base) (s t : CPU) : CPU := by
  classical
  exact {t with mem := ⟨fun p => if (scope c.ctx.domain (callee c.ctx)).exclusive p then
    t.mem.cells p else s.mem.cells p⟩}

variable {p : Addr}
theorem overlay_in (hp : (scope c.ctx.domain (callee c.ctx)).exclusive p) :
    (overlay c s t).mem.cells p = t.mem.cells p := by simp [overlay,hp]

theorem overlay_out (hp : ¬(scope c.ctx.domain (callee c.ctx)).exclusive p) :
    (overlay c s t).mem.cells p = s.mem.cells p := by simp [overlay,hp]

structure Origin (c : Caller base) (s : CPU) : Prop where
  seen : callee c.ctx = restrictedCPU (sc c.cpu) s
  frame : ∀ p, ¬(sc c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

theorem Caller.origin (c : Caller base) : ∃ s, Origin c s := by
  obtain ⟨s,_,seen,unchanged⟩ := restore_replay (scope := sc c.cpu) c.dispatch.path c.cpu rfl
  exact ⟨s,seen,unchanged⟩

theorem Visit.agree (v : Visit e es t) (o : Origin c s) :
    BorrowAgreement (sc c.cpu).protected (overlay c s t) t := by
  refine ⟨rfl,rfl,?_⟩
  intro p hp
  by_cases hit : (scope c.ctx.domain (callee c.ctx)).exclusive p
  · exact overlay_in hit
  rw [overlay_out hit]
  rcases hp with shared|owned
  · exact (o.frame p (fun inside => c.separate p inside shared)).trans (v.shared p shared).symm
  · have a : t.mem.cells p = (callee c.ctx).mem.cells p :=
      (QuotientInDomain.RISCV64.DomainSerial.frame v.run p (e.preserves p (.inr owned)) hit).trans (e.owned p owned)
    rw [o.seen,owned_cells _ s p owned] at a
    exact a.symm

noncomputable def shadow (c : Caller base) (s t : CPU) := restrictedCPU (sc c.cpu) (overlay c s t)

theorem Origin.stable (o : Origin c s) : Stable c.ctx (callee c.ctx) (shadow c s t) := by
  intro p hp
  have eq : (shadow c s t).mem.cells p = (restrictedCPU (sc c.cpu) s).mem.cells p := by
    simp only [shadow,restrictedCPU,view_mem,restrictMem,overlay_out hp]
  exact eq.trans (congrArg (fun u : CPU => u.mem.cells p) o.seen).symm

theorem shadow_in (hp : (scope c.ctx.domain (callee c.ctx)).exclusive p) :
    (shadow c s t).mem.cells p = t.mem.cells p :=
  (owned_cells _ (overlay c s t) _ (c.own p hp)).trans (overlay_in hp)

theorem Visit.transport (v : Visit e es t) (o : Origin c s) (p : Addr) :
    DomainSerial.Flags p (callee c.ctx).mem (shadow c s t).mem := by
  by_cases hp : (scope c.ctx.domain (callee c.ctx)).exclusive p
  · exact (v.flags p (c.own p hp)).trans (DomainSerial.Flags.same (shadow_in hp))
  · exact DomainSerial.Flags.same (o.stable p hp)

theorem Origin.code (o : Origin c s) : Loaded (images c.cpu.pc) (shadow c s t).mem := by
  have prev := c.dispatch.active.ready.code
  have stable (r : Piece) (i : Nat) (hi : i < Crypto.Keccak256.byteLength ((images c.cpu.pc).bytes r)) :
      (shadow c s t).mem.cells ((images c.cpu.pc).address r + BitVec.ofNat 64 i) =
      (callee c.ctx).mem.cells ((images c.cpu.pc).address r + BitVec.ofNat 64 i) := by
    apply o.stable
    exact fun hit => c.separate _ (c.own _ hit) (.inl ⟨r,i,by omega,rfl⟩)
  refine ⟨fun r i hi => (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
    (stable r i hi))).trans (prev.bytes r i hi),?_⟩
  intro r i hi
  have pre : Loaded (images c.cpu.pc) (callee c.ctx).mem := prev
  simpa only [Arm64.Memory.perm,stable r i hi] using pre.readOnly r i hi

theorem Visit.active (v : Visit e es t) (o : Origin c s) : Active c.ctx (shadow c s t) := by
  have h := c.dispatch
  have a := h.preserved (o.stable (t := t))
  exact ⟨h.active.ready.transport (fun p => (v.transport o p).perm) (fun p => (v.transport o p).read)
    o.code a.frame,fun p hp => (a.saved p hp).trans (h.active.saved p hp)⟩

end Crypto.Kzg.Evaluate.RISCV64
