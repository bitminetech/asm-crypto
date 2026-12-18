import Proofs.BlsAggregate.RISCVParse
import Proofs.BlsG2Add.RISCVTrace
import Proofs.BlsG2Add.RISCVCount

set_option maxRecDepth 23000
set_option maxHeartbeats 3200000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsG2Add.RISCV64 (Invocation CallResult native_call call_public route_count traceBound Path)
open Crypto.BlsG2Double (pointValue readPoint pointRegion)
open EthLib.Cryptography.Bls (G1 G2)

structure Summing (o : CPU) (i : Nat) (p q : G2) (t : CPU) : Prop where
  entry : t.pc = Child.add.receiver o.pc
  link : t.reg 1#5 = o.pc + 206#64
  regs : Registers o i (side i) t
  first : t.reg 10#5 = (layoutAt o).address (side i)
  second : t.reg 11#5 = (layoutAt o).low + 288#64
  dest : t.reg 12#5 = (layoutAt o).address (!(side i))
  data : Operands (layoutAt o) (savedMemory o) i p q t.mem

variable {o s t u : CPU} {i : Nat} {p q : G2}

theorem Adding.enter (a : Adding o i p q s) : Summing o i p q (addEntry s) := by
  obtain ⟨pc,link,sp,x,y,dst,r0,r1,r2,r3,r4,m⟩ := add_entry o.pc s a.position.pc
  have r := a.position.regs
  refine ⟨pc,link,⟨sp.trans r.stack,r0.trans r.destination,r1.trans r.cursor,
    r2.trans r.count,r3.trans r.left,r4.trans r.right⟩,x.trans r.left,?_,dst.trans r.right,?_⟩
  · rw [y,r.stack]
  · rw [m];exact a.data



theorem Summing.finish (v : Placed o) {base : Addr} {call : Invocation base}
    (r : Summing o i p q call.cpu) (z : CallResult call u) :
    Added o i (G1.add p q) u := by
  refine ⟨⟨z.caller.pc.trans r.link,⟨z.caller.sp.trans r.regs.stack,
    (z.caller.saved 3).trans r.regs.destination,(z.caller.saved 4).trans r.regs.cursor
    ,(z.caller.saved 5).trans r.regs.count,(z.caller.saved 6).trans r.regs.left
    ,(z.caller.saved 7).trans r.regs.right⟩⟩,r.data.sum v.good ?_ ?_⟩
  · intro x away temp
    apply z.outside
    · change ¬(Crypto.Baseline.Region.mk (call.cpu.reg 2#5 - 2064#64) 2064).Contains x
      rw [r.regs.stack]
      exact fun hit => away (v.good.localStack 2064 (by change 2064 ≤ 2624; decide) x hit)
    · change ¬(pointRegion (call.cpu.reg 12#5)).Contains x
      rw [r.dest]
      rw [Stack.buffer_eq] at temp
      exact temp
  · have val := z.value
    change pointValue u.mem (call.cpu.reg 12#5) = BlsG2Add.reference
      (readPoint call.cpu.mem (call.cpu.reg 10#5))
      (readPoint call.cpu.mem (call.cpu.reg 11#5)) at val
    rw [r.dest,r.first,r.second] at val
    exact val

theorem add_children {a b : Invocation (Child.add.receiver o.pc)} {other : CPU}
    (v : Placed o) (w : Placed other) (same : o.pc = other.pc)
    (stack : o.reg 2#5 = other.reg 2#5)
    (l : Summing o i p q a.cpu) (r : Summing other i p q b.cpu) :
    ∃ x y e, e.length = traceBound ∧
      Path a.cpu a.cpu e x ∧ Path b.cpu b.cpu e y ∧
      Added o i (G1.add p q) x ∧ Added other i (G1.add p q) y := by
  have eq : layoutAt o = layoutAt other := by rw [layoutAt,layoutAt,stack]
  have pub : BlsG2Add.RISCV64.SamePublic a.cpu b.cpu := by
    constructor
    · rw [l.entry,r.entry,same]
    · rw [l.regs.stack,r.regs.stack,eq]
    · rw [l.first,r.first,eq]
    · rw [l.second,r.second,eq]
    · rw [l.dest,r.dest,eq]
    · exact l.link.trans ((congrArg (fun base => base + 206#64) same).trans r.link.symm)
  obtain ⟨x,e,ax,ex,hx⟩ := native_call a
  obtain ⟨y,f,by',ey,hy⟩ := native_call b
  have obs := call_public a b pub ex ey
  subst f
  exact ⟨x,y,e,route_count ex,ax,by',l.finish v hx,r.finish w hy⟩

#print axioms Adding.enter
#print axioms Summing.finish
#print axioms add_children

end Crypto.BlsAggregate.RISCV64
