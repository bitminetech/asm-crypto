import Proofs.BlsAggregate.X86Parse
import Proofs.BlsG2Add.X86Trace
import Proofs.BlsG2Add.X86Count

set_option maxRecDepth 23000
set_option maxHeartbeats 3200000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView read64_write64)
open Crypto.BlsG2Add.X86_64 (Invocation CallResult native_call call_public route_count traceBound Path)
open Crypto.BlsG2Double (pointValue readPoint pointRegion)
open EthLib.Cryptography.Bls (G1 G2)

structure Summing (o : Cpu) (i : Nat) (p q : G2) (t : Cpu) : Prop where
  entry : t.rip = Child.add.receiver o.rip
  link : t.mem.readSize .q (t.regs.get .rsp) = o.rip + 394#64
  regs : CallRegs o i t
  live : t.ms = none
  first : t.regs.get .rdi = (layoutAt o).address (side i)
  second : t.regs.get .rsi = (layoutAt o).low + 288#64
  dest : t.regs.get .rdx = (layoutAt o).address (!(side i))
  data : Operands (layoutAt o) (savedMemory o) i p q (byteView t.mem)

variable {o s t u : Cpu} {i : Nat} {p q : G2}

theorem Adding.enter (v : Placed o) (a : Adding o i p q s) : Summing o i p q (addEntry o.rip s) := by
  obtain ⟨pc,sp,x,y,dst,r0,r1,r2,r3,r4,m,l⟩ := add_entry o.rip s a.position.pc a.position.live
  have r := a.position.regs
  refine ⟨pc,?_,⟨?_,r0.trans r.destination,r1.trans r.cursor,r2.trans r.count,r3.trans r.left,
    r4.trans r.right⟩,l,x.trans r.left,?_,dst.trans r.right,?_⟩
  · rw [sp,m,read64_write64];rfl
  · rw [sp,r.stack]
  · rw [y,r.stack]
  · exact a.data.scratch v.good (push_outside v r.stack _ m)

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

theorem Summing.finish (v : Placed o) {base : Val} {call : Invocation base}
    (r : Summing o i p q call.cpu) (z : CallResult call u) :
    Added o i (G1.add p q) u := by
  refine ⟨⟨z.caller.pc.trans r.link,⟨?_,
    (z.caller.saved 1).trans r.regs.destination,(z.caller.saved 2).trans r.regs.cursor
    ,(z.caller.saved 3).trans r.regs.count,(z.caller.saved 4).trans r.regs.left
    ,(z.caller.saved 5).trans r.regs.right⟩,z.caller.live⟩,r.data.sum v.good ?_ ?_⟩
  · rw [z.caller.stack,r.regs.stack,BitVec.sub_add_cancel]
  · intro x away temp
    have h := z.outside x (by
      rw [BlsG2Add.X86_64.stackRegion,r.regs.stack]
      exact fun hit => away (v.good.pushStack 1976 (by change 1976 + 8 ≤ 2464; decide) x hit)) (by
      change ¬(pointRegion (call.cpu.regs.get .rdx)).Contains x
      rw [r.dest]
      rw [Stack.buffer_eq] at temp
      exact temp)
    simp only [byteView,Arm64.Memory.ofFn,h]
  · have val := z.value
    change pointValue (byteView u.mem) (call.cpu.regs.get .rdx) = BlsG2Add.reference
      (readPoint (byteView call.cpu.mem) (call.cpu.regs.get .rdi))
      (readPoint (byteView call.cpu.mem) (call.cpu.regs.get .rsi)) at val
    rw [r.dest,r.first,r.second] at val
    exact val

theorem add_children {a b : Invocation (Child.add.receiver o.rip)} {other : Cpu}
    (v : Placed o) (w : Placed other) (same : o.rip = other.rip)
    (stack : o.regs.get .rsp = other.regs.get .rsp)
    (l : Summing o i p q a.cpu) (r : Summing other i p q b.cpu) :
    ∃ x y e, e.length = traceBound ∧
      Path a.cpu a.authority a.cpu e x ∧ Path b.cpu b.authority b.cpu e y ∧
      Added o i (G1.add p q) x ∧ Added other i (G1.add p q) y := by
  have eq : layoutAt o = layoutAt other := by rw [layoutAt,layoutAt,stack]
  have pub : BlsG2Add.X86_64.SamePublic a.cpu b.cpu := by
    constructor
    · rw [l.entry,r.entry,same]
    · rw [l.regs.stack,r.regs.stack,eq]
    · rw [l.first,r.first,eq]
    · rw [l.second,r.second,eq]
    · rw [l.dest,r.dest,eq]
    · exact l.link.trans ((congrArg (fun base => base + 394#64) same).trans r.link.symm)
  obtain ⟨x,e,ax,ex,hx⟩ := native_call a
  obtain ⟨y,f,by',ey,hy⟩ := native_call b
  have obs := call_public a b pub ex ey
  subst f
  exact ⟨x,y,e,route_count ex,ax,by',l.finish v hx,r.finish w hy⟩

#print axioms Adding.enter
#print axioms Summing.finish
#print axioms add_children

end Crypto.BlsAggregate.X86_64
