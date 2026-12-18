import Proofs.BlsAggregate.RISCVParserPair
import Proofs.BlsG2Add.RISCVOriginal
import Proofs.BlsG2Add.RISCVTrace
import Proofs.BlsG2Add.RISCVCount

set_option maxRecDepth 23000
set_option maxHeartbeats 3200000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsG2Uncompress.RISCV64 (Walk)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read64)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG2Add.RISCV64 (Caller clip CallResult native_call call_public route_count traceBound Path)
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


theorem add_walk {start : CPU} {e : List (List Access)} (run : Path start s e t)
    (placed : Crypto.BlsG2Add.RISCV64.Placed start s) : Walk s e t := by
  induction run with
  | nil => exact .nil _
  | segment img front _ ih =>
    have walk := Path.leaf img front
    exact .append (.scalar ⟨placed.image img,placed.exec img⟩ img.verified front)
      (ih (walk.keeps_placed placed))

theorem Summing.finish (v : Placed o) {base : Addr} {call : Caller base} {e : List (List Access)}
    (r : Summing o i p q call.cpu) (path : Path (clip call).cpu (clip call).cpu e u)
    (z : CallResult (clip call) u) :
    ∃ x, Run call.cpu e x ∧ Added o i (G1.add p q) x := by
  obtain ⟨x,run,eq,frame⟩ := restore_walk (add_walk path (clip call).placed)
    (sc := BlsG2Add.RISCV64.scopeAt call.cpu) (full := call.cpu) rfl
  have fix : BlsG2Uncompress.RISCV64.Fixed call.cpu x := by
    intro j hj
    have fact := path.platform (clip call).placed j (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hj)
    rw [eq] at fact
    exact fact
  rw [eq] at z
  refine ⟨x,⟨run,fix⟩,⟨⟨z.caller.pc.trans r.link,⟨z.caller.sp.trans r.regs.stack,
    (z.caller.saved 3).trans r.regs.destination,(z.caller.saved 4).trans r.regs.cursor,
    (z.caller.saved 5).trans r.regs.count,(z.caller.saved 6).trans r.regs.left,
    (z.caller.saved 7).trans r.regs.right⟩⟩,r.data.sum v.good ?_ ?_⟩⟩
  · intro y away temp
    apply frame
    rintro (dst|stk)
    · change (pointRegion (call.cpu.reg 12#5)).Contains y at dst
      rw [r.dest] at dst
      rw [Stack.buffer_eq] at temp
      exact temp dst
    · change (Crypto.Baseline.Region.mk (call.cpu.reg 2#5 - 2064#64) 2064).Contains y at stk
      rw [r.regs.stack] at stk
      exact away (v.good.localStack 2064 (by change 2064 ≤ 2624; decide) y stk)
  · have val := z.value
    let sc := BlsG2Add.RISCV64.scopeAt call.cpu
    change pointValue (view sc x).mem (call.cpu.reg 12#5) = BlsG2Add.reference
      (readPoint (view sc call.cpu).mem (call.cpu.reg 10#5))
      (readPoint (view sc call.cpu).mem (call.cpu.reg 11#5)) at val
    rw [r.dest,r.first,r.second] at val
    simpa only [pointValue,view_mem,readPoint,readFp2,readWords,restricted_read64] using val

theorem add_children {a b : Caller (Child.add.receiver o.pc)} {other : CPU}
    (v : Placed o) (w : Placed other) (same : o.pc = other.pc)
    (stack : o.reg 2#5 = other.reg 2#5)
    (l : Summing o i p q a.cpu) (r : Summing other i p q b.cpu) :
    ∃ x y e, e.length = traceBound ∧
      Run a.cpu e x ∧ Run b.cpu e y ∧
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
  obtain ⟨x,e,ax,ex,hx⟩ := native_call (clip a)
  obtain ⟨y,f,by',ey,hy⟩ := native_call (clip b)
  have obs := call_public (clip a) (clip b) ⟨pub.pc,pub.sp,pub.first,pub.second,pub.output,pub.link⟩ ex ey
  subst f
  obtain ⟨u,lu,hu⟩ := l.finish v (call := a) ax hx
  obtain ⟨t,rt,ht⟩ := r.finish w (call := b) by' hy
  exact ⟨u,t,e,route_count ex,lu,rt,hu,ht⟩

#print axioms Adding.enter
#print axioms add_walk
#print axioms Summing.finish
#print axioms add_children

end Crypto.BlsAggregate.RISCV64
