import Proofs.BlsG2MulNegX.X86Neg

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
namespace Crypto.BlsG2MulNegX.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace called)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG2Mul (Holds)

variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c : Invocation base} {s u v w t : Cpu} {e f : Trace}

structure Product (c : Invocation base) (v : Cpu) extends Active c v where
  pc : v.rip = base+35#64
  pos : v.regs.get .rbx = X86_64.pos c.cpu
  neg : v.regs.get .rbp = X86_64.neg c.cpu
  value : Holds (byteView v.mem) (X86_64.pos c.cpu) (positive (inputPoint c.cpu))

theorem MulReady.returned (h : MulReady c u)
    (r : BlsG2Mul.Standard.X86_64.CallResult (BlsG2Mul.Standard.X86_64.clip h.resources) v) : Product c v := by
  have out := r.value
  change Holds (byteView v.mem) (BlsG2Mul.Standard.X86_64.output u)
    (BlsG2Mul.reference (BlsG2Mul.Standard.X86_64.inputScalar u) (BlsG2Mul.Standard.X86_64.inputPoint u)) at out
  unfold BlsG2Mul.Standard.X86_64.inputScalar BlsG2Mul.Standard.X86_64.inputPoint at out
  rw [h.dst,h.key,h.src,h.toCurrent.scalar,h.toCurrent.input.decode_eq] at out
  have same : ∀ p, ¬(BlsG2Mul.Standard.X86_64.scopeAt (mulBase base) u).exclusive p → v.mem.read p = u.mem.read p :=
    r.outside
  have stack : v.regs.get .rsp = u.regs.get .rsp+8#64 := r.caller.stack
  refine ⟨⟨h.toCurrent.advance r.caller.live ?_,?_,?_⟩,r.caller.pc.trans h.ret,
    (r.caller.saved 0).trans h.pos,(r.caller.saved 1).trans h.neg,out⟩
  · intro p away
    have eq := same p (by
      rintro (a|a)
      · rw [h.dst] at a;exact away ⟨.pos,a⟩
      · exact away ⟨.stack,h.inside p a⟩)
    simp only [byteView,Arm64.Memory.ofFn,eq]
  · rw [stack,h.sp,BitVec.sub_add_cancel]
  · intro p hit
    refine (same p ?_).trans (h.slots p hit)
    rintro (a|a)
    · rw [h.dst] at a;exact c.disjoint .stack .pos (by decide) p ⟨c.saved_inside p hit,a⟩
    · exact h.away p ⟨a,hit⟩

theorem Product.enter (h : Product c v) :
    Path c.cpu c.authority v (negEvents v) (second base v) ∧ NegReady c (second base v) := by
  have path := neg_site _ h.pc h.live c.negTarget h.toCurrent.code ⟨c.access.code,c.wx⟩ h.toActive.writable
  have m := sign_effect v h.live
  have sp : (second base v).regs.get .rsp = v.regs.get .rsp-8#64 := by
    rw [second,called,Regs.get_set_same,m.stack]
  have memory : (second base v).mem = v.mem.writeSize .q (v.regs.get .rsp-8#64) (base+46#64) := by
    simp only [second,called,m.memory,m.stack]
  obtain ⟨inner,link⟩ := h.toActive.nested _ (u := second base v) m.live sp memory
  refine ⟨Path.wrapper (c := c) path,inner,rfl,link,?_,?_,h.value.preserve (n := byteView (second base v).mem)
    (c.destValid .pos) ?_⟩
  · simp (config := {decide := true}) [BlsG2Neg.X86_64.source,second,called,Regs.get_set_ne,m.src,h.pos]
  · simp (config := {decide := true}) [BlsG2Neg.X86_64.destination,second,called,Regs.get_set_ne,m.dst,h.neg]
  · intro p hit
    rw [memory,byteView_write64,h.sp,← link_base]
    exact BlsG1Add.ARM64.word_store_outside _ _ _ c.link_valid
      (fun j => c.disjoint .stack .pos (by decide) p ⟨c.link_inside p j,hit⟩)

structure Signed (c : Invocation base) (t : Cpu) extends Active c t where
  pc : t.rip = base+46#64
  status : t.regs.get .rax = 0#64
  plus : Holds (byteView t.mem) (pos c.cpu) (positive (inputPoint c.cpu))
  minus : Holds (byteView t.mem) (neg c.cpu) (negative (inputPoint c.cpu))

theorem NegReady.returned (h : NegReady c w) (r : BlsG2Neg.X86_64.Result h.resources t)
    (same : ∀ p, ¬(BlsG2Neg.X86_64.scope (negBase base) w).exclusive p → t.mem.read p = w.mem.read p) :
    Signed c t := by
  have eth := r.ethlib
  change BlsG2Neg.EthLibResult (BlsG2Neg.pointAt (byteView w.mem) (BlsG2Neg.X86_64.source w))
    (BlsG2Neg.pointAt (byteView t.mem) (BlsG2Neg.X86_64.destination w)) at eth
  rw [h.src,h.dst] at eth
  have stack : t.regs.get .rsp = w.regs.get .rsp+8#64 := r.stack
  refine ⟨⟨h.toCurrent.advance r.live ?_,?_,?_⟩,r.returns.trans h.ret,r.statusCode,
    h.value.preserve (n := byteView t.mem) (c.destValid .pos) ?_,neg_output h.value eth⟩
  · intro p away
    have eq := same p (by
      rintro (a|a)
      · rw [h.dst] at a;exact away ⟨.neg,a⟩
      · exact away ⟨.stack,h.inside p a⟩)
    simp only [byteView,Arm64.Memory.ofFn,eq]
  · rw [stack,h.sp,BitVec.sub_add_cancel]
  · intro p hit
    refine (same p ?_).trans (h.slots p hit)
    rintro (a|a)
    · rw [h.dst] at a;exact c.disjoint .stack .neg (by decide) p ⟨c.saved_inside p hit,a⟩
    · exact h.away p ⟨a,hit⟩
  · intro p hit
    have eq := same p (by
      rintro (a|a)
      · rw [h.dst] at a;exact c.disjoint .pos .neg (by decide) p ⟨hit,a⟩
      · exact c.disjoint .pos .stack (by decide) p ⟨hit,h.inside p a⟩)
    simp only [byteView,Arm64.Memory.ofFn,eq]

theorem Signed.finish (a : Signed c t) :
    Path c.cpu c.authority t (parentTrace restoreCaller t) (execute restoreCaller t) ∧
      Returned c.cpu t (execute restoreCaller t) := by
  have link : t.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
    rw [byteView_read64,byteView_read64]
    apply read64_eq_of_cells
    intro i
    exact a.toCurrent.preserved .link _ (caller_region_contains_offset _ (c.sourceValid .link) _ i.isLt)
  have ret := restore_effect c.cpu t ⟨a.sp,a.live,c.returnCanonical,link,c.saved_valid,a.slots⟩
  have rights := restore_data t c.authority a.live (by
    intro i hi
    have addr : t.regs.get .rsp+8#64 = (entrySaved c.cpu).base := by
      rw [a.sp]
      unfold activeStack entrySaved savedBase
      change c.cpu.regs.get .rsp-56#64+8#64 = c.cpu.regs.get .rsp-48#64
      bv_omega
    rw [addr]
    by_cases inside : i < 48
    · exact c.readDest .stack _ (c.saved_inside _ (caller_region_contains_offset _ c.saved_valid _ inside))
    · have next : (entrySaved c.cpu).base+BitVec.ofNat 64 i =
          (entryLink c.cpu).base+BitVec.ofNat 64 (i-48) := by
        rw [show i = 48+(i-48) by omega,BitVec.ofNat_add]
        change c.cpu.regs.get .rsp-48#64+(48#64+_) = c.cpu.regs.get .rsp+_
        rw [← BitVec.add_assoc,BitVec.sub_add_cancel]
        simp
      rw [next]
      exact c.reads .link _ (caller_region_contains_offset _ (c.sourceValid .link) _ (by change _ < 8;omega)))
  exact ⟨Path.wrapper (c := c) (fragment_replay checked.2.2.2.2.2.1 a.pc a.toCurrent.code
    ⟨c.access.code,c.wx⟩ rights ret.live),ret⟩

#print axioms Signed.finish
#print axioms NegReady.returned
#print axioms MulReady.returned
end Crypto.BlsG2MulNegX.X86_64
