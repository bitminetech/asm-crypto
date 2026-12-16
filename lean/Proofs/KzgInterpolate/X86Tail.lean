import Proofs.KzgInterpolate.X86Transition
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000
namespace Crypto.Kzg.Interpolate.X86_64
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
variable {profile : Profile} {base : Val} {s u v : Cpu} {c : Invocation profile base s}
  {env : Environment c} {tick : Nat} {es : List Event}

theorem Transition.shared (t : Transition c env tick u es v) (p : Val)
    (hit : (scope profile base s).shared p) : v.mem.read p = u.mem.read p := by
  apply t.stable p (.inl hit)
  obtain ⟨r,l,h⟩ := hit
  exact fun q => c.frameFixed _ l p ⟨c.link_in_frame _ q,h⟩

theorem Transition.buffers (t : Transition c env tick u es v) (x : Answer (poly s) (table s) (byteView s.mem) (byteView u.mem)) :
    Answer (poly s) (table s) (byteView s.mem) (byteView v.mem) := by
  apply answer_of_cells c.polyValid c.tableValid x.coefficients x.roots
  intro p hit
  apply same_cell_of_read
  apply t.stable p (.inr (.inr hit.symm))
  intro q
  exact hit.elim (fun h => c.stackPoly p ⟨c.link_in_frame p q,h⟩)
    (fun h => c.frameTable p ⟨c.link_in_frame p q,h⟩)

theorem Result.invert (h : Result profile base s u) (c : Invocation profile base s) (env : Environment c)
    (tick : Nat) (target : canonical (invertBase profile base) = true) :
    ∃ v, Transition c env tick u (invertTrace profile base (s.regs.get .rsp - 56#64)) v ∧
      InverseEntry profile base s v := by
  have fixed (p : Val) (hit : (scope profile base s).shared p) : u.mem.read p = s.mem.read p := by
    apply h.unchanged p (.inl hit)
    obtain ⟨r,l,h⟩ := hit
    rintro (f | a | d)
    · exact c.frameFixed _ l _ ⟨f,h⟩
    · exact c.tableFixed _ l _ ⟨a,h⟩
    · exact c.polyFixed _ l _ ⟨d,h⟩
  obtain ⟨v,t,pc,sp,live,link,src,dst,vals,roots⟩ := c.invert_transition env tick
    (fun p hit => fixed p (static_held hit)) h.stack h.live target h.pc
  exact ⟨v,t,pc,sp,src.trans h.shift,dst.trans (congrArg (· + 2048#64) h.roots),
    vals.trans h.dest,roots.trans h.roots,t.buffers h.value,link,live,
    fun p hit => (t.shared p hit).trans (fixed p hit)⟩

theorem Inverting.Run.enter_shift {e : FullEnvironment profile base s}
    {a : Inverting c e u tick} (run : a.Run es v) (target : canonical (shiftBase profile base) = true) :
    ∃ w, Transition c (restrictEnv e) (tick + es.length) v (shiftTrace profile base (s.regs.get .rsp - 56#64)) w ∧
      ShiftEntry profile base s w := by
  have ret := run.returns
  have stack : v.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    refine ret.stack.trans ((congrArg (· + 8#64) a.h.stack).trans ?_)
    rw [childStack,show (64#64 : Val) = 56#64 + 8#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  obtain ⟨w,t,pc,sp,live,link,vals,count,source⟩ := c.shift_transition (restrictEnv e) (tick + es.length)
    (fun _ hit => run.fixed a hit) stack ret.live target (ret.pc.trans a.h.link)
  have fixed (p : Val) (hit : staticRegion profile base s p) : w.mem.read p = s.mem.read p :=
    (t.shared p (static_held hit)).trans (run.fixed a hit)
  have x := run.scaled a
  refine ⟨w,t,pc,sp,vals.trans (ret.dest.trans a.h.vals),count,
    source.trans (congrArg (· + 2048#64) (ret.source.trans a.h.roots)),
    ⟨t.buffers x.toAnswer,?_⟩,?_,a.basis.aligned,live,link,
    fun r l p h => fixed p ⟨_,suffix_immutable l,h⟩⟩
  · exact (factor_kept (c.fixedValid _ factor_listed) (by rfl)
      (fun p h => same_cell_of_read (t.shared p ⟨_,factor_listed,h⟩))).trans x.factor
  · rw [← byteView_read64]
    apply Eq.trans _ c.reverseOrder
    rw [byteView_read64,byteView_read64]
    apply read64_eq_of_cells
    intro j
    exact same_cell_of_read (fixed _ ⟨orderRegion profile base,by simp [immutable],
      caller_region_contains_offset _ (c.fixedValid _ order_listed) _ j.isLt⟩)

end Crypto.Kzg.Interpolate.X86_64
