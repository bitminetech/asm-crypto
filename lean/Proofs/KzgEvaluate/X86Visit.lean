import Proofs.KzgEvaluate.X86Overlay

namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Kzg.QuotientInDomain (Generated)
open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess byteView)
open Crypto.Kzg.Domain.Qualified.X86_64 (scope shifted)

set_option maxHeartbeats 420000
set_option maxRecDepth 20000

variable {c d : Context} {s t u : Cpu} {m : Mem}

structure Entry (c : Context) (env : Environment c.scope) (m : Mem) : Prop where
  resources : Resources c
  run : Schedule c.adx c.base c.auth env 0 c.entry (preludeTrace c) {(callee c) with mem := m}
  held : KeepsBorrowed c.scope (callee c).mem.read m.read

variable {env : Environment c.scope}

theorem Resources.enter (h : Resources c) (env : Environment c.scope) : ∃ m, Entry c env m := by
  obtain ⟨m,run,held⟩ := h.dispatched.path.scheduled env h.rights c.held 0 c.entry.mem (KeepsBorrowed.refl _ _)
  exact ⟨m,h,run,held⟩

def Dispatched.installed (h : Dispatched c s) (im : DomainImage c)
    (held : KeepsBorrowed c.scope s.mem.read m.read) :
    Crypto.Kzg.Domain.Qualified.X86_64.Invocation c.profile c.domain {s with mem := m} := by
  have bytes : Crypto.Kzg.Domain.Qualified.X86_64.StaticBytes c.profile c.domain {s with mem := m} :=
    im.loaded _ (fun p hp => (same_cells (held p (.inl (.inr (.inl hp))))).trans
      (h.outside p (im.staticStack p hp)))
  exact {
    authority := c.domainAuth
    pc := h.pc
    live := h.live
    stackSpace := h.space.1
    align := h.space.2
    destinationAligned := (h.qualified im).destinationAligned
    rootsAligned := im.layout.rootsAligned
    inputAligned := im.layout.inputAligned
    orderAligned := im.layout.orderAligned
    strideAligned := im.layout.strideAligned
    rootOrder := bytes.rootOrder
    reverseOrder := bytes.reverseOrder
    reverseStride := bytes.reverseStride
    returnAddress := (congrArg canonical (h.link_stable held)).trans im.resume
    fixedValid := h.shared_valid im
    tableValid := (h.qualified im).tableValid
    frameFixed := h.no_stack im
    tableFixed := h.no_table im
    frameTable := h.apart
    readable := h.readable im
    writable := h.writable
    permissions := (h.qualified im).permissions
    parentCode := bytes.parentCode
    parentExecute := im.layout.parentExecute
    reversalCode := bytes.reversalCode
    reversalExecute := im.layout.reversalExecute
    rootsCode := bytes.rootsCode
    rootsExecute := im.layout.rootsExecute
    multiplyCode := bytes.multiplyCode
    multiplyExecute := im.layout.multiplyExecute
    generator := bytes.generator
    radix := bytes.radix
    modulus := bytes.modulus
    inverse := bytes.inverse
    rootExponent := bytes.rootExponent
    tableOne := bytes.tableOne
    powerOne := bytes.powerOne
  }


def Entry.call (e : Entry c env m) : Domain.Qualified.X86_64.Call c.profile c.domain :=
  ⟨{(callee c) with mem := m},e.resources.dispatched.installed e.resources.domain e.held⟩

def Entry.ambient (e : Entry c env m) : Domain.Qualified.X86_64.Environment e.call.ready :=
  shifted env (preludeTrace c).length e.resources.dispatched.cover e.resources.dispatched.own

theorem Entry.ret (e : Entry c env m) :
    e.call.cpu.mem.readSize .q (e.call.cpu.regs.get .rsp) = c.resumePC :=
  e.resources.dispatched.link_stable e.held

structure Visit (e : Entry c env m) (es : List Event) (t : Cpu) : Prop where
  run : Domain.Qualified.X86_64.Scheduled e.call e.ambient es t

variable {e : Entry c env m} {es : List Event}

theorem Visit.stable (v : Visit e es t) : Stable c (callee c) (overlay c (callee c) t) := by
  intro p hp
  apply same_cells
  by_cases held : c.scope.protected p
  · rw [overlay_in _ _ _ _ held]
    have eq := QuotientInDomain.X86_64.DomainSerial.frame v.run p
      (fun k s => env.keeps ((preludeTrace c).length + k) s p held) hp
    exact eq.trans (e.held p held)
  · exact overlay_out _ _ _ _ held

theorem Visit.returned (v : Visit e es t) : ReturnedDomain c (overlay c (callee c) t) := by
  have h := e.resources.dispatched
  have l := h.active.ready.layout
  have g := v.run.safe.1
  have st := v.stable
  have preserved := h.preserved st
  have frozen (p) (off : ¬c.auth.writable p) : (overlay c (callee c) t).mem.read p = (callee c).mem.read p := by
    have eq := st p (fun hit => off ((h.writable p hit).2.1))
    simpa only [view,byteView,Arm64.Memory.ofFn,Option.some.injEq,Prod.mk.injEq,true_and] using eq
  have active : Active c (overlay c (callee c) t) :=
    ⟨h.active.ready.transport frozen preserved.frame,fun p hp => (preserved.saved p hp).trans (h.active.saved p hp)⟩
  have roots : c.req.roots.base = e.call.cpu.regs.get .rdi := by
    rw [← h.table_eq]
    rfl
  have value : Generated c.req.roots (view t) := by
    intro i j
    rw [roots]
    exact g.value i j
  have sp : t.regs.get .rsp = c.frame.low := by
    have k : t.regs.get .rsp = (callee c).regs.get .rsp + 8#64 := g.stack
    rw [k,h.stack,BitVec.sub_add_cancel]
  refine ⟨⟨g.link.trans e.ret,g.live,⟨sp,
    (g.saved 0).trans h.dest,(g.saved 2).trans h.point,(g.saved 1).trans h.poly,
    (g.saved 3).trans h.roots,(g.saved 4).trans h.factors,(g.saved 5).trans h.inverse⟩,
    Generated.keep (r := c.req) value l.valid ?_⟩,active,h.shared st⟩
  exact fun p hp => same_cells (overlay_in c _ _ p (.inr (.inr (.inl (l.valid.rootPart p hp)))))

end Crypto.Kzg.Evaluate.X86_64
