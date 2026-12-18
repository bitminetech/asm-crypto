import Proofs.BlsG2Add.ARMOriginal
import Proofs.BlsAggregate.ARMRound
import Proofs.BlsAggregate.ARMLaunch
import Proofs.BlsAggregate.ChildStack
import Proofs.BlsG2Add.ARMCallTrace
import Proofs.BlsG2Add.ARMCallFacts

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG2Add.ARM64 (Resources clipped layout_view initialPoint scopeAt CallResult native_call call_count call_events stepsBound)
open Crypto.BlsG2Double (pointValue readPoint pointRegion)
open EthLib.Cryptography.Bls (G1 G2)

structure Summing (o : State) (i : Nat) (p q : G2) (t : State) : Prop where
  entry : t.pc = addBase o.pc
  link : t.readReg64 .lr = o.pc + 220#64
  regs : Registers o i (side i) t
  live : t.status = .Running
  first : t.readReg64 .x0 = (layoutAt o).address (side i)
  second : t.readReg64 .x1 = (layoutAt o).low + 288#64
  dest : t.readReg64 .x2 = (layoutAt o).address (!(side i))
  data : Operands (layoutAt o) (savedMemory o) i p q t.mem

variable {o s t u : State} {i : Nat} {p q : G2}

theorem Adding.enter (a : Adding o i p q s) : Summing o i p q (addEntry s) := by
  obtain ⟨pc,link,sp,x,y,dst,r0,r1,r2,r3,r4,m,l⟩ := add_entry o.pc s a.position.pc
  have r := a.position.regs
  refine ⟨pc,link,⟨sp.trans r.stack,r0.trans r.destination,r1.trans r.cursor,
    r2.trans r.count,r3.trans r.left,r4.trans r.right⟩,l.trans a.position.live,
    x.trans r.left,?_,dst.trans r.right,?_⟩
  · rw [y,r.stack]
  · rw [m];exact a.data

open Crypto.BlsFp12Mul.ARM64 (view view_mem restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)

theorem Summing.finish (v : Placed o) {base : Address} {call : Resources base}
    (r : Summing o i p q call.cpu) (z : CallResult (clipped call) (view (scopeAt base call.cpu) u))
    (intact : ∀ x, ¬(scopeAt base call.cpu).exclusive x → u.mem.cells x = call.cpu.mem.cells x) :
    Added o i (G1.add p q) u := by
  refine ⟨⟨z.caller.returns.trans r.link,⟨z.caller.stack.trans r.regs.stack,
    (z.caller.saved 3).trans r.regs.destination,(z.caller.saved 4).trans r.regs.cursor,
    (z.caller.saved 5).trans r.regs.count,(z.caller.saved 6).trans r.regs.left,
    (z.caller.saved 7).trans r.regs.right⟩,z.caller.live⟩,r.data.sum v.good ?_ ?_⟩
  · intro x away temp
    apply intact
    intro hit
    apply hit.elim _ _
    · change ¬(pointRegion (call.cpu.readReg64 .x2)).Contains x
      rw [r.dest]
      rw [Stack.buffer_eq] at temp
      exact temp
    · rw [BlsG2Add.ARM64.stackRegion,r.regs.stack]
      exact fun hit => away (v.good.localStack 2048 (by change 2048 ≤ 2592; decide) x hit)
  · have val : pointValue u.mem (BlsG2Add.ARM64.layout call.cpu).destination =
        BlsG2Add.reference (initialPoint call.cpu false) (initialPoint call.cpu true) := by
      have expected := z.value
      have start : (clipped call).cpu = view (scopeAt base call.cpu) call.cpu := rfl
      rw [start] at expected
      simpa only [initialPoint,pointValue,readPoint,layout_view,readFp2,view_mem,readWords,restricted_read64] using expected
    change pointValue u.mem (call.cpu.readReg64 .x2) = BlsG2Add.reference
      (readPoint call.cpu.mem (call.cpu.readReg64 .x0)) (readPoint call.cpu.mem (call.cpu.readReg64 .x1)) at val
    rw [r.dest,r.first,r.second] at val
    exact val

theorem add_children {a b : Resources (addBase o.pc)} {other : State}
    (v : Placed o) (w : Placed other) (same : o.pc = other.pc)
    (stack : o.sp = other.sp) (aligned : (addBase o.pc).toNat % 4 = 0)
    (l : Summing o i p q a.cpu) (r : Summing other i p q b.cpu) :
    ∃ x y e, e.length = stepsBound ∧
      LinkedExecution (imageAt o.pc) a.cpu e x ∧ LinkedExecution (imageAt other.pc) b.cpu e y ∧
      Added o i (G1.add p q) x ∧ Added other i (G1.add p q) y := by
  have eq : layoutAt o = layoutAt other := by rw [layoutAt,layoutAt,stack]
  have pub : BlsG2Add.ARM64.SamePublic a.cpu b.cpu := by
    constructor
    · rw [l.first,r.first,eq]
    · rw [l.second,r.second,eq]
    · rw [l.dest,r.dest,eq]
    · rw [l.regs.stack,r.regs.stack,eq]
    · rw [l.link,r.link,same]
  have pair : BlsG2Add.ARM64.SamePublic (clipped a).cpu (clipped b).cpu :=
    ⟨pub.first,pub.second,pub.destination,pub.stack,pub.link⟩
  obtain ⟨_,e,ax',ex,hx⟩ := native_call (clipped a) aligned
  obtain ⟨_,f,by0,ey,hy⟩ := native_call (clipped b) aligned
  obtain ⟨x,ax,vx,fx⟩ := restore_linked_path (scope := scopeAt (addBase o.pc) a.cpu) ax' a.cpu rfl
  obtain ⟨y,by',vy,fy⟩ := restore_linked_path (scope := scopeAt (addBase o.pc) b.cpu) by0 b.cpu rfl
  rw [vx] at hx
  rw [vy] at hy
  have path : LinkedExecution (imageAt other.pc) b.cpu e y := by
    rw [← same,call_events (clipped a) (clipped b) pair ex ey]
    exact embed_add by'
  exact ⟨x,y,e,call_count ex,embed_add ax,path,l.finish v hx fx,r.finish w hy fy⟩

#print axioms Adding.enter
#print axioms Summing.finish
#print axioms add_children

end Crypto.BlsAggregate.ARM64
