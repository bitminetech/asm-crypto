import Proofs.BlsG2Compress.X86Leaves

namespace Crypto.BlsG2Compress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)

local notation "byteScope" => Crypto.BlsFpToBytes.X86_64.StandardCall.scope
local notation "finished" => Crypto.BlsFpToBytes.X86_64.StandardCall.finished
local notation "BytePath" => Crypto.BlsFpToBytes.X86_64.StandardCall.Path

def Coefficient.encoding (i : Coefficient) (origin : Cpu) : List UInt8 :=
  let affine := (Crypto.BlsG2Affine.decode (point origin)).toAffine
  (fieldBytes (match i with | .high => affine.1.c1 | .low => affine.1.c0)).toList

theorem Coefficient.destination_inside {base : Val} (c : Invocation base) (i : Coefficient) (p : Val)
    (h : (i.destination c.cpu).Contains p) : (output c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.validOutput i.output_bound p h

structure AfterBytes {base : Val} (c : Invocation base) (i : Coefficient) (before out : Cpu) : Prop where
  cursor : Cursor base c.cpu out (i.child.offset+5)
  mask : out.regs.get .r12 = before.regs.get .r12
  encoding : (readLimbs out.mem (i.destination c.cpu).base).bytes.toList = i.encoding c.cpu
  unchanged : ∀ p, ¬(regionSlice (frame c.cpu) 1232 288).Contains p → ¬(i.destination c.cpu).Contains p →
    out.mem.read p = before.mem.read p
  context : Context c out

set_option maxRecDepth 19000 in
set_option maxHeartbeats 5800000 in
theorem bytes_result {base : Val} (c : Invocation base) (i : Coefficient) {s : Cpu}
    (cur : Cursor base c.cpu s (i.child.offset - i.child.argumentBytes)) (ctx : Context c s)
    (canonical : (readLimbs s.mem (i.source c.cpu).base).value < Crypto.BlsFpNeg.modulus)
    (encoding : Crypto.BlsFpToBytes.reference (readLimbs s.mem (i.source c.cpu).base).bytes = i.encoding c.cpu)
    {a b d : List Event}
    (path : BytePath (bytesInvocation (bytes_entered c i cur canonical)
      (ctx.advance (call_replay c i.child cur (ctx.loaded .wrapper)))) a b d) :
    AfterBytes c i s (finished (bytesInvocation (bytes_entered c i cur canonical)
      (ctx.advance (call_replay c i.child cur (ctx.loaded .wrapper))))) := by
  let e := bytes_entered c i cur canonical
  let call := call_replay c i.child cur (ctx.loaded .wrapper)
  let inv := bytesInvocation e (ctx.advance call)
  let out := finished inv
  have shape := enter_effect i.child base s cur.pc cur.live (c.childCanonical i.child)
  have shown := inv.return_facts path.result
  have result := inv.encoded_bytes path.result
  have input : readLimbs (bytesEntry i s).mem (i.source c.cpu).base =
      readLimbs s.mem (i.source c.cpu).base := by
    apply limbs_agree _ (regionSlice_valid _ _ _ (frame_valid c) i.source_bound)
    intro p held
    exact nested_link_unchanged c cur p (fun h =>
      regionSlices_disjoint _ _ _ _ _ (frame_valid c) i.link_before i.source_bound p ⟨h,held⟩)
  rw [bytesInvocation_cpu, e.input, e.output, input] at result
  have keep (p : Val) (work : ¬(regionSlice (frame c.cpu) 1232 288).Contains p)
      (dst : ¬(i.destination c.cpu).Contains p) : out.mem.read p = s.mem.read p := by
    have safe : ¬(byteScope (Callee.toHigh.base base) inv.cpu).exclusive p := by
      rw [bytesInvocation_cpu]
      rintro (held | held)
      · have owns := field_owned _ _ e.stackAddress
        have inside := Crypto.HMACSHA256.regionSlice_subset (frame c.cpu) 1232 280 1232 288
          (frame_valid c) (by decide) (by decide) (by decide : 1232+288 ≤ 1784) p (by
            change (spill c.cpu 280).Contains p
            exact owns ▸ held)
        exact work inside
      · exact dst (e.output ▸ held)
    have outsideLink : ¬(nestedLink c.cpu).Contains p := fun h => work
      (Crypto.HMACSHA256.regionSlice_subset _ 1512 8 1232 288 (frame_valid c)
        (by decide) (by decide) (by decide : 1232+288 ≤ 1784) p h)
    exact (path.linked.keeps_unwritable p (fun w => safe (inv.permissions.write p w))).trans
      (nested_link_unchanged c cur p outsideLink)
  refine ⟨⟨shown.pc.trans e.link, ?_, (shown.saved 0).trans (shape.input.trans cur.input),
    (shown.saved 1).trans (shape.output.trans cur.output), shown.live⟩,
    (shown.saved 2).trans shape.flags, result.trans encoding, keep, ?_⟩
  · change out.regs.get .rsp = stack c.cpu - 264#64
    rw [shown.stack, show Crypto.BlsFpCanonical.X86_64.StandardCall.stack inv.cpu = _ from e.stackAddress]
    bv_omega
  · exact context_after c ctx (fun p away => keep p (fun h => away (.inr
      (regionSlice_inside _ 1232 288 (frame_valid c) (by decide : 1232+288 ≤ 1784) p h)))
      (fun h => away (.inl (i.destination_inside c p h))))

set_option maxRecDepth 19500 in
set_option maxHeartbeats 6800000 in
theorem bytes_pair {base : Val} (i : Coefficient) (a b : Invocation base) (pub : SamePublic a.cpu b.cpu)
    {s t : Cpu} (left : Cursor base a.cpu s (i.child.offset - i.child.argumentBytes))
    (right : Cursor base b.cpu t (i.child.offset - i.child.argumentBytes)) (ctxA : Context a s) (ctxB : Context b t)
    (canA : (readLimbs s.mem (i.source a.cpu).base).value < Crypto.BlsFpNeg.modulus)
    (canB : (readLimbs t.mem (i.source b.cpu).base).value < Crypto.BlsFpNeg.modulus)
    (encA : Crypto.BlsFpToBytes.reference (readLimbs s.mem (i.source a.cpu).base).bytes = i.encoding a.cpu)
    (encB : Crypto.BlsFpToBytes.reference (readLimbs t.mem (i.source b.cpu).base).bytes = i.encoding b.cpu) :
    ∃ outA outB events, events.length ≤ 3 + Crypto.BlsFpToBytes.X86_64.StandardCall.stepBound ∧
      LinkedReplay (leaves base) a.authority s events outA ∧ LinkedReplay (leaves base) b.authority t events outB ∧
      AfterBytes a i s outA ∧ AfterBytes b i t outB := by
  let frontA := call_replay a i.child left (ctxA.loaded .wrapper)
  let frontB := call_replay b i.child right (ctxB.loaded .wrapper)
  let eA := bytes_entered a i left canA
  let eB := bytes_entered b i right canB
  let invA := bytesInvocation eA (ctxA.advance frontA)
  let invB := bytesInvocation eB (ctxB.advance frontB)
  have sp : stack s = stack t := by rw [left.stack,right.stack,pub.stack]
  have source : (i.source a.cpu).base = (i.source b.cpu).base := by
    unfold Coefficient.source regionSlice frame Crypto.HMACSHA256.stackRegion
    rw [pub.stack]
  have destination : (i.destination a.cpu).base = (i.destination b.cpu).base := by
    change (output a.cpu).base + BitVec.ofNat 64 i.outputOffset =
      (output b.cpu).base + BitVec.ofNat 64 i.outputOffset
    rw [pub.output]
  have security : Crypto.BlsFpToBytes.X86_64.StandardCall.SamePublic invA invB := by
    unfold Crypto.BlsFpToBytes.X86_64.StandardCall.SamePublic
    rw [bytesInvocation_cpu, bytesInvocation_cpu, eA.input, eB.input,eA.output,eB.output]
    exact ⟨eA.stackAddress.trans ((congrArg (· - 272#64) pub.stack).trans eB.stackAddress.symm),
      source,destination,eA.link.trans eB.link.symm⟩
  obtain ⟨p,q,r,first⟩ := invA.native_path
  obtain ⟨u,v,w,second⟩ := invB.native_path
  have same := Crypto.BlsFpToBytes.X86_64.StandardCall.public_trace security first second
  have rearA := first.linked
  have rearB := second.linked
  rw [bytesInvocation_cpu,bytesInvocation_authority] at rearA rearB
  have fullB := (lift_wrapper frontB).append (lift_to_bytes rearB)
  rw [← same, args_public i.child (right.pc.trans left.pc.symm) right.live left.live, ← sp] at fullB
  refine ⟨_,_,_,?_,(lift_wrapper frontA).append (lift_to_bytes rearA),fullB,
    bytes_result a i left ctxA canA encA first,bytes_result b i right ctxB canB encB second⟩
  have count (ops : List Instr) (s : Cpu) : (Crypto.HMACSHA256.X86_64.rangeEvents ops s).length = ops.length := by
    induction ops generalizing s with
    | nil => rfl
    | cons j tail ih => simp only [Crypto.HMACSHA256.X86_64.rangeEvents,List.length_cons,ih]
  have wrapperCount (ops : List Instr) (s : Cpu) : (wrapperEvents ops s).length = ops.length := by
    induction ops generalizing s with
    | nil => rfl
    | cons j tail ih => simp only [wrapperEvents,List.length_cons,ih]
  have children : (Crypto.BlsFpToBytes.X86_64.StandardCall.events invA p q r).length =
      Crypto.BlsFpToBytes.X86_64.StandardCall.stepBound := by
    simp only [Crypto.BlsFpToBytes.X86_64.StandardCall.events,List.length_append,List.length_singleton,count,
      first.child.wrapper.event_count,first.child.inner.event_count,first.child.tail.event_count,
      Crypto.BlsFpToBytes.X86_64.StandardCall.stepBound,Crypto.BlsFpCanonical.X86_64.StandardCall.stepBound]
  simp only [List.length_append,List.length_singleton,wrapperCount,children]
  cases i <;> decide

end Crypto.BlsG2Compress.X86_64
