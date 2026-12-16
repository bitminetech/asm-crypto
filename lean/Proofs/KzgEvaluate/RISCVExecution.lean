import Proofs.KzgEvaluate.RISCVVisit

namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Kzg.QuotientInDomain (Generated)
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



variable {e : Entry c env m mem} {es : Events} {t s : CPU}

theorem Visit.returned (v : Visit e es t) (o : Origin c s) : ReturnedDomain c.ctx (shadow c s t) := by
  have h := c.dispatch
  have r := v.run.safe.1
  have roots : c.ctx.req.roots.base = (callee c.ctx).reg 10#5 := by
    rw [← h.table_eq]
    rfl
  have generated : Generated c.ctx.req.roots (view t) := by
    intro i j
    rw [roots]
    exact r.value i j
  have result : DomainResult c.ctx (shadow c s t) := by
    refine ⟨r.link.trans h.ret,trivial,⟨r.stack.trans h.stack,
      (r.saved 2).trans h.dest,(r.saved 4).trans h.point,(r.saved 3).trans h.poly,
      (r.saved 5).trans h.roots,(r.saved 6).trans h.factors,
      (r.saved 7).trans h.inverse⟩,Generated.keep (r := c.ctx.req) generated h.active.ready.layout.valid ?_⟩
    intro p hp
    exact shadow_in (c := c) (s := s) (t := t) (p := p) (.inr (by rw [h.table_eq];exact hp))
  exact ⟨result,v.active o,h.shared o.stable⟩

theorem Visit.site (v : Visit e es t) (r : Piece) (i : Nat)
    (hi : i < Crypto.Keccak256.byteLength ((images c.cpu.pc).bytes r) + 2) :
    t.mem.cells ((images c.cpu.pc).address r + BitVec.ofNat 64 i) =
      c.cpu.mem.cells ((images c.cpu.pc).address r + BitVec.ofNat 64 i) :=
  v.shared _ (.inl ⟨r,i,hi,rfl⟩)

theorem Visit.code (v : Visit e es t) : Loaded (images c.cpu.pc) t.mem := by
  refine ⟨fun r i hi => (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
    (v.site r i (by omega)))).trans (c.code.bytes r i hi),?_⟩
  intro r i hi
  simpa only [Arm64.Memory.perm,v.site r i (by omega)] using c.code.readOnly r i hi

theorem Visit.initial_code (v : Visit e es t) (o : Origin c s) :
    Loaded (images c.cpu.pc) (overlay c s t).mem := by
  have cell (r : Piece) (i : Nat) (hi : i < Crypto.Keccak256.byteLength ((images c.cpu.pc).bytes r)) :=
    (v.agree o).memory _ (c.held _ ⟨r,i,by omega,rfl⟩)
  refine ⟨fun r i hi => (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
    (cell r i hi))).trans (v.code.bytes r i hi),?_⟩
  intro r i hi
  simpa only [Arm64.Memory.perm,cell r i hi] using v.code.readOnly r i hi

theorem Visit.place (v : Visit e es t) (r : Piece) :
    ChunkCodePlacement ((images c.cpu.pc).bytes r) ((images c.cpu.pc).address r) t.mem :=
  ⟨(c.place r).window,(canExec_cells_eq _ _ _ _ (v.site r)).trans (c.place r).executable,(c.place r).packed⟩

theorem Visit.reg (v : Visit e es t) (i) (hi : i = 3#5 ∨ i = 4#5) :
    t.reg i = c.cpu.reg i := by
  have mem' : i ∈ ([3#5,4#5] : List (BitVec 5)) := by rcases hi with rfl|rfl <;> decide
  exact (v.run.safe.1.fixedRegisters i mem').trans (e.regs i hi)

namespace DomainSerial
open Crypto.Kzg.QuotientInDomain.RISCV64.DomainSerial
open Crypto.Kzg.Domain.Qualified.RISCV64
def Through {base : Addr} (c : Call base) (env : Environment base c.cpu)
    (trace : List (List Access)) (out : CPU) (mFinish : Machine) : Prop :=
  ∃ (before roots prepare reverse finish : List (List Access)) (start mid entry swapped : CPU)
    (mStart mRoot mCall mBit : Machine),
    trace = (((before ++ roots) ++ prepare) ++ reverse) ++ finish ∧
    SailWrapper env.schedule 0 env.machine c.cpu before mStart start ∧
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.SailRun (narrow env.schedule c.ready.root_protected)
      before.length mStart start roots mRoot mid ∧
    SailWrapper env.schedule (before.length + roots.length) mRoot mid prepare mCall entry ∧
    (∃ (borrow : BorrowScope) (subset : ∀ p, borrow.protected p → (scope base c.cpu).protected p),
    borrow = reverseScope base c.cpu ∧ BitSail (narrow env.schedule subset)
      (before.length + roots.length + prepare.length) mCall entry reverse mBit swapped) ∧
    SailWrapper env.schedule (before.length + roots.length + prepare.length + reverse.length)
      mBit swapped finish mFinish out ∧
    StateAgrees mFinish out ∧ SystemRegistersAgree env.machine mFinish


theorem finish {i : Addr} {a : Call i} {env : Environment i a.cpu}
    {trace : Events} {out : CPU} (run : Scheduled a env trace out) :
    ∃ n, Through a env trace out n ∧ StateAgrees n out ∧ SystemRegistersAgree env.machine n := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,s₁,s₂,s₃,s₄,m₁,m₂,m₃,m₄,n,eq,p,q,r,u,v,agree,stable⟩ := run.positive
  exact ⟨n,⟨a₁,a₂,a₃,a₄,a₅,s₁,s₂,s₃,s₄,m₁,m₂,m₃,m₄,eq,p,q,r,u,v,agree,stable⟩,agree,stable⟩
end DomainSerial

def Execution (c : Caller base) (env : c.Environment) (events : Events) (out : CPU) : Prop :=
  ∃ (m : Machine) (mem : Arm64.Memory) (e : Entry c env m mem) (n final : Machine) (t : CPU) (es fs : Events),
    events = (preludeTrace c.ctx ++ es) ++ fs ∧ DomainSerial.Through e.call e.ambient es t n ∧
    SailRun c.cpu.pc env.schedule ((preludeTrace c.ctx).length + es.length) n t fs final out ∧
    StateAgrees final out ∧ SystemRegistersAgree c.machine final

structure ScheduledResult (c : Caller base) (out : CPU) : Prop extends Result c.cpu out where
  gp : out.reg 3#5 = c.cpu.reg 3#5
  tp : out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (sc c.cpu).protected p → ¬(sc c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

end Crypto.Kzg.Evaluate.RISCV64
