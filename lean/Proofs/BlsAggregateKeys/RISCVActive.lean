import Proofs.BlsAggregateKeys.RISCVSchedule
import Proofs.BlsAggregateKeys.RISCVBranches

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.BlsG1Double (pointRegion pointValue coordinates readPoint)
open Crypto.BlsFp6Mul.RISCV64 (view)
open EthLib.Cryptography.Bls (G1 Fp BLSPubkey)

set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

def list (s : CPU) := (header s).keys s.mem

structure Public (a b : CPU) : Prop where
  pc : a.pc = b.pc
  stack : a.reg 2#5 = b.reg 2#5
  input : listBase a = listBase b
  output : (output a).base = (output b).base
  layout : header a = header b
  keys : list a = list b
  link : a.reg 1#5 = b.reg 1#5

def Outside (s : CPU) (p : Addr) :=
  (sc s).exclusive p ∧ ¬(layoutAt s).callee.Contains p ∧ ¬(layoutAt s).workspace.Contains p

structure Active (s : Session) (t : Position) : Prop where
  running : Running s t
  stack : t.cpu.reg 2#5 = s.cpu.reg 2#5 - 496#64
  memory : ∀ x, Outside s.cpu x → t.cpu.mem.cells x = (saved (localCPU s s.first)).mem.cells x

structure Registers (s : CPU) (i : Nat) (t : CPU) : Prop where
  output : t.reg 18#5 = (output s).base
  key : t.reg 19#5 = ((header s).slot i).base
  count : t.reg 20#5 = (header s).remaining i

structure Ready (s : Session) (i : Nat) (ks : Keys) (p : G1 Fp) (t : Position) : Prop where
  active : Active s t
  pc : t.cpu.pc = s.cpu.pc+134#64
  regs : Registers s.cpu i t.cpu
  suffix : (list s.cpu).drop i = ks
  value : pointValue t.cpu.mem (layoutAt s.cpu).low = coordinates p

variable {s : Session} {t u : Position} {e : Events} {x : CPU}

theorem Session.workspace (s : Session) (p : Addr) (hit : (layoutAt s.cpu).workspace.Contains p) :
    (sc s.cpu).exclusive p :=
  .inl (s.res.placed.good.inside _ _ s.res.placed.good.workspace_fits p hit)

theorem Session.acc (s : Session) (p : Addr) (hit : (pointRegion (layoutAt s.cpu).low).Contains p) :
    (sc s.cpu).exclusive p := s.workspace p (s.res.placed.good.acc_inside _ hit)

theorem local_pc (s : Session) (t : Position) : (localCPU s t).pc = t.cpu.pc := rfl
theorem local_reg (s : Session) (t : Position) (i) : (localCPU s t).reg i = t.cpu.reg i := rfl

theorem local_owned (s : Session) (t : Position) (p : Addr) (hit : (sc s.cpu).exclusive p) :
    (localCPU s t).mem.cells p = t.cpu.mem.cells p := restricted_owned _ _ _ hit

theorem Visible.cells (vis : Visible s x u) (mem : x.mem = (localCPU s t).mem)
    (p : Addr) (hit : (sc s.cpu).exclusive p) : u.cpu.mem.cells p = t.cpu.mem.cells p := by
  rw [← vis.owned _ hit,mem,local_owned s t p hit]

theorem Active.next (a : Active s t) (run : Route s t e u) (vis : Visible s x u)
    (sp : x.reg 2#5 = (localCPU s t).reg 2#5) (mem : x.mem = (localCPU s t).mem) :
    Active s u :=
  ⟨a.running.next run,(vis.reg _).symm.trans (sp.trans a.stack),
    fun p h => (vis.cells mem p h.1).trans (a.memory p h)⟩

theorem Visible.point (vis : Visible s x u) (mem : x.mem = (localCPU s t).mem) :
    pointValue u.cpu.mem (layoutAt s.cpu).low = pointValue t.cpu.mem (layoutAt s.cpu).low :=
  point_agrees _ _ _ s.res.placed.acc.1 (fun p h => vis.cells mem p (s.acc _ h))

theorem Route.unchanged (path : Route s t e u) {scope : BorrowScope}
    (own : ∀ i ∈ e, ∀ a ∈ i, CallAccess scope (memoryEvent a)) (p : Addr)
    (held : (sc s.cpu).exclusive p) (away : ¬scope.exclusive p) :
    u.cpu.mem.cells p = t.cpu.mem.cells p :=
  path.path.run.frame p (.inr held) (fun i hi a ha write => away ((own i hi a ha).2.1 p write))

theorem Active.child (a : Active s t) (run : Route s t e u) (sp : u.cpu.reg 2#5 = t.cpu.reg 2#5)
    {scope : BorrowScope} (own : ∀ i ∈ e, ∀ a ∈ i, CallAccess scope (memoryEvent a))
    (away : ∀ p, Outside s.cpu p → ¬scope.exclusive p) : Active s u :=
  ⟨a.running.next run,sp.trans a.stack,
    fun p h => (run.unchanged own p h.1 (away p h)).trans (a.memory p h)⟩

end Crypto.BlsAggregateKeys.RISCV64
