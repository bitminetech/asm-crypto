import Proofs.BlsAggregate.X86Round
import Proofs.BlsAggregate.X86Launch
import Proofs.BlsAggregate.ChildStack
import Proofs.BlsG2Uncompress.X86Serial

set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte byteView counter_frame read64_write64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG2Uncompress.X86_64 (callerFrame callerOutput callerEncoded CallerResult CallerPublic callerPoint)
open EthLib.Cryptography.Bls (G2 BLSSignature)

variable {o s t u : Cpu} {i : Nat} {p : G2} {k : BLSSignature} {tail : Signatures}

theorem push_inside (v : Placed o) (stack : s.regs.get .rsp = (layoutAt o).low) (p : Val)
    (h : DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p) : (layoutAt o).callee.Contains p := by
  obtain ⟨j,bound,rfl⟩ := h
  have pos : s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j =
      ((layoutAt o).callee).base + BitVec.ofNat 64 (2456+j) := by
    rw [stack,Stack.callee_eq]
    change _ = ((layoutAt o).low - 2464#64) + _
    rw [BitVec.ofNat_add]
    bv_omega
  rw [pos]
  exact caller_region_contains_offset _ v.good.child_valid _
    (by change j < 8 at bound;change _ < 2464;omega)

theorem push_outside (v : Placed o) (stack : s.regs.get .rsp = (layoutAt o).low) (link : Val)
    (mem : t.mem = s.mem.writeSize .q (s.regs.get .rsp-8#64) link)
    (x : Val) (off : ¬(layoutAt o).callee.Contains x) :
    (byteView t.mem).cells x = (byteView s.mem).cells x := by
  rw [mem]
  have same : (s.mem.writeSize .q (s.regs.get .rsp-8#64) link).read x = s.mem.read x := by
    apply counter_frame
    by_contra h
    apply off
    apply push_inside v stack
    exact ⟨(x-(s.regs.get .rsp-8#64)).toNat, by change _ < 8;omega,
      by simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq];rw [BitVec.add_comm,BitVec.sub_add_cancel]⟩
  simp only [byteView,Arm64.Memory.ofFn,same]

structure CallRegs (o : Cpu) (i : Nat) (t : Cpu) : Prop where
  stack : t.regs.get .rsp = (layoutAt o).low - 8#64
  destination : t.regs.get .rbp = (output o).base
  cursor : t.regs.get .r12 = ((header o).slot i).base
  count : t.regs.get .r13 = (header o).remaining i
  left : t.regs.get .r14 = (layoutAt o).address (side i)
  right : t.regs.get .r15 = (layoutAt o).address (!(side i))

structure Parsing (o : Cpu) (i : Nat) (k : BLSSignature) (p : G2) (t : Cpu) : Prop where
  entry : t.rip = Child.parse.receiver o.rip
  link : t.mem.readSize .q (t.regs.get .rsp) = o.rip + 370#64
  regs : CallRegs o i t
  live : t.ms = none
  source : t.regs.get .rdi = ((header o).slot i).base
  dest : t.regs.get .rsi = (layoutAt o).low + 288#64
  bytes : callerEncoded t = k
  acc : Accumulator (layoutAt o) (savedMemory o) i p (byteView t.mem)

theorem RoundReady.parse (r : RoundReady o i (k::tail) p s) (v : Placed o) :
    Parsing o i k p (parseEntry o.rip s) := by
  obtain ⟨pc,sp,src,dst,a,b,c,d,e,m,l⟩ := parse_entry o.rip s r.position.pc r.position.live
  have regs := r.position.regs
  have acc := r.acc.scratch v.good (push_outside v regs.stack _ m)
  have input := src.trans regs.cursor
  refine ⟨pc,?_,⟨?_,a.trans regs.destination,b.trans regs.cursor,
    c.trans regs.count,d.trans regs.left,e.trans regs.right⟩,l,input,?_,?_,acc⟩
  · rw [sp,m,read64_write64];rfl
  · rw [sp,regs.stack]
  · rw [dst,regs.stack]
  · rw [callerEncoded,input]
    exact (saved_frame o v.good).read v acc.stable (i := i) (tail := tail) ⟨r.suffix⟩

theorem Parsing.finish (v : Placed o) (r : Parsing o i k p t) (z : CallerResult t u)
    (frame : ∀ x, ¬(callerFrame t).Contains x → ¬(callerOutput t).Contains x →
      u.mem.read x = t.mem.read x) : Decompressed o i k p u := by
  have f : ∀ x, ¬(layoutAt o).callee.Contains x → ¬(layoutAt o).point.Contains x →
      (byteView u.mem).cells x = (byteView t.mem).cells x := by
    intro x away tmp
    have h := frame x (by
      rw [callerFrame,r.regs.stack]
      exact fun h => away (v.good.pushStack 1728 (by change 1728 + 8 ≤ 2464; decide) x h)) (by
      rw [callerOutput,r.dest]
      rw [Stack.point_eq] at tmp
      exact tmp)
    simp only [byteView,Arm64.Memory.ofFn,h]
  refine ⟨⟨z.abi.returnPC.trans r.link,⟨?_,(z.abi.saved 1).trans r.regs.destination,
    (z.abi.saved 2).trans r.regs.cursor,(z.abi.saved 3).trans r.regs.count,
    (z.abi.saved 4).trans r.regs.left,(z.abi.saved 5).trans r.regs.right⟩,z.abi.live⟩,?_⟩
  · rw [z.abi.stack,r.regs.stack,BitVec.sub_add_cancel]
  · apply r.acc.parsed v.good f
    · have h := z.value
      rw [r.bytes] at h
      unfold BlsG2Uncompress.status
      cases eq : BlsG2Uncompress.reference k <;> rw [eq] at h <;> exact h.1
    · intro q success
      have h := z.value
      rw [r.bytes,success] at h
      have point : callerPoint t u = q := h.2
      rw [callerPoint,r.dest] at point
      exact point

#print axioms push_inside
#print axioms push_outside
#print axioms RoundReady.parse
#print axioms Parsing.finish

end Crypto.BlsAggregate.X86_64
