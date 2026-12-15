import Proofs.BlsFinalExponentiation.X86Lane

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Keccak256 (byteLength)

variable [FeatureProfile] {start other : Cpu} {a b : Authority} {sp : Val}
  {l : Layout} {s t u : Cpu} {st : Stage} {events : List Event}

theorem Placed.target (p : Placed start s a) (site : Site) :
    canonical (callee site start.rip) = true := by
  have atEntry (i : Image) (good : 0 < byteLength i.bytes) : canonical (i.address start) = true := by
    simpa using ((p.execute i).code 0 good).1
  rw [callee]
  cases site.op with
  | inverse =>
    have h := atEntry (.inverse .wrapper) (by
      simp only [Image.bytes,BlsFp12Inverse.X86_64.Image.bytes,BlsFp12Inverse.X86_64.selectedInstructions]
      split <;> decide +kernel)
    rw [Op.x86Delta]
    cases hasADX <;> exact h
  | multiply r =>
    have h := atEntry (.multiply .wrapper) (by
      simp only [Image.bytes,BlsFp12MulStandard.X86_64.Image.bytes,BlsFp12MulStandard.X86_64.selectedInstructions]
      split <;> decide +kernel)
    rw [Op.x86Delta]
    cases hasADX <;> exact h
  | frobenius =>
    have h := atEntry (.frobenius .wrapper) (by
      simp only [Image.bytes,BlsFp12Frobenius.X86_64.Image.bytes,BlsFp12Frobenius.X86_64.selectedInstructions]
      split <;> decide +kernel)
    rw [Op.x86Delta]
    cases hasADX <;> exact h
  | power e =>
    have h := atEntry (.power .wrapper) (by
      simp only [Image.bytes,BlsFp12CyclotomicPow.X86_64.Image.bytes]
      decide +kernel)
    rw [Op.x86Delta]
    cases hasADX <;> exact h
  | conjugate =>
    exact atEntry (.conjugate .wrapper) (by
      simp only [Image.bytes,BlsFp12Conjugate.X86_64.Image.bytes]
      decide +kernel)

theorem complete_step (valid : l.Valid) (cursor : Cursor start a sp l st.start s)
    (entry : Launch start a l st u)
    (setup : LinkedReplay (wrapperFamily start.rip) a s (segmentTrace st s) u)
    (mem : LinkWrite l s u) (stack : u.regs.get .rsp = s.regs.get .rsp - 8#64)
    (run : Path start a u events t) (stop : Returned l st.site u t) :
    One (lane start a sp l valid) st s t (segmentTrace st s ++ events) := by
  have effect := mem.effect valid stop.effect
  have frame : Frame l s t := by
    constructor
    intro p held
    have eq := effect.outside p (fun hit => held (.inl hit))
      (fun hit => held (.inr ⟨st.site.dst,entry.inputs.mutable,hit⟩))
    simpa only [byteView,Arm64.Memory.ofFn,Option.some.injEq,Prod.mk.injEq,true_and] using eq
  have rsp : t.regs.get .rsp = sp := by
    rw [stop.stack,stack,cursor.stack]
    bv_omega
  exact ⟨Path.wrapper setup run,
    ⟨stop.pc.trans entry.link,stop.live,rsp,cursor.aligned,cursor.available,cursor.child,cursor.valid,
      stop.pointers entry.pointers,cursor.resources.advance frame.cells,fun _ => stop.status⟩,frame,effect⟩

theorem step_pair (x y : Cpu) (a b : Authority) (sp : Val) (pc : x.rip = y.rip) (valid : l.Valid)
    (stride : st.start + argumentBytes st.site = st.call) (next : st.next = st.call + 5)
    (argsCode : checkFragment (instructions hasADX) st.start (arguments st.site) = true)
    (jump : decodeAt st.call = some (call hasADX st.site st.call)) (fits : st.call ≤ 458) :
    PairStep (lane x a sp l valid) (lane y b sp l valid) st := by
  intro s t left right one two
  change Cursor x a sp l st.start s at left
  change Cursor y b sp l st.start t at right
  have lim : st.next ≤ 463 := by omega
  obtain ⟨p,lx,ls,lm⟩ := dispatch left.pointers left.live left.pc left.resources.placed
    fits stride next argsCode jump (left.resources.placed.target _) left.slot
  obtain ⟨q,rx,rs,rm⟩ := dispatch right.pointers right.live right.pc right.resources.placed
    fits stride next argsCode jump (right.resources.placed.target _) right.slot
  obtain ⟨f,lf⟩ := left.launch one lx ls lm lim
  obtain ⟨g,rf⟩ := right.launch two rx rs rm lim
  have eqsp := left.stack.trans right.stack.symm
  have trace := trace_public st (s := s) (t := t) (by rw [left.pc,right.pc,pc]) eqsp left.live right.live
  obtain ⟨u,v,e,count,first,second,hu,hv⟩ := child_pair f.toAtCall g.toAtCall (by rw [ls,rs,eqsp])
    pc f.ready g.ready
  refine ⟨u,v,segmentTrace st s ++ e,?_,complete_step valid left f p lf ls first hu,?_⟩
  · simp only [segmentTrace,List.length_append,observations_length,List.length_cons,List.length_nil]
    exact Nat.add_le_add (Nat.le_refl _) count
  · rw [trace]
    exact complete_step valid right g q rf rs second hv

end Crypto.BlsFinalExponentiation.X86_64
