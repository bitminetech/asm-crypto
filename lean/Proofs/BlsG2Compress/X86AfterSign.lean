import Proofs.BlsG2Compress.X86SignCall

namespace Crypto.BlsG2Compress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)

local notation "signScope" => Crypto.BlsFp2SignBit.X86_64.StandardCall.scope
local notation "SignPath" => Crypto.BlsFp2SignBit.X86_64.StandardCall.Path
local notation "finished" => Crypto.BlsFp2SignBit.X86_64.StandardCall.finished
local notation "signInput" => Crypto.BlsFp2SignBit.X86_64.StandardCall.inputRegion
local notation "signOutput" => Crypto.BlsFp2SignBit.X86_64.StandardCall.outputRegion
local notation "component" => Crypto.BlsFp2SignBit.X86_64.StandardCall.coefficient

def signOf (origin : Cpu) : Val := BitVec.ofNat 64 (EthLib.Cryptography.Bls.Fp2.signBit
  (Crypto.BlsG2Affine.decode (point origin)).toAffine.2).toNat

structure AfterSign {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  cursor : Cursor base c.cpu t 191
  mask : t.regs.get .r12 = s.regs.get .r12
  word : t.mem.readSize .q (signArea c.cpu).base = signOf c.cpu
  unchanged : ∀ p, ¬(signFrame c.cpu).Contains p → ¬(signArea c.cpu).Contains p → t.mem.read p = s.mem.read p
  context : Context c t

theorem AfterBytes.keeps_field {base : Val} {c : Invocation base} {i : Coefficient} {s t : Cpu}
    (done : AfterBytes c i s t) (offset : Nat) (beginning : 1520 ≤ offset) (fit : offset+48 ≤ 1784) :
    readLimbs t.mem (regionSlice (frame c.cpu) offset 48).base =
      readLimbs s.mem (regionSlice (frame c.cpu) offset 48).base := by
  apply limbs_agree _ (regionSlice_valid _ _ _ (frame_valid c) fit)
  intro p held
  apply done.unchanged p
  · exact fun h => regionSlices_disjoint _ 1232 288 offset 48 (frame_valid c) beginning fit p ⟨h,held⟩
  · exact fun h => c.stackOutput p ⟨regionSlice_inside _ _ _ (frame_valid c) fit p held,i.destination_inside c p h⟩

theorem AfterBytes.keeps_y {base : Val} {c : Invocation base} {i : Coefficient} {s t : Cpu}
    (done : AfterBytes c i s t) :
    readCoordinate t (affineY c.cpu).base = readCoordinate s (affineY c.cpu).base := by
  have lo := done.keeps_field 1616 (by decide) (by decide)
  have hi := done.keeps_field 1664 (by decide) (by decide)
  change readLimbs t.mem (affineY c.cpu).base = readLimbs s.mem (affineY c.cpu).base at lo
  unfold readCoordinate
  rw [lo,sign_y_slot,hi]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6300000 in
theorem sign_result {base : Val} (c : Invocation base) {s t u : Cpu} {a b : List Event}
    (cur : Cursor base c.cpu s 173) (ctx : Context c s)
    (valid : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate s (affineY c.cpu).base))
    (spec : Crypto.BlsFp2SignBit.reference (readCoordinate s (affineY c.cpu).base).c0
      (readCoordinate s (affineY c.cpu).base).c1 = signOf c.cpu)
    (path : SignPath (signInvocation (sign_entered c cur valid)
      (ctx.advance (call_replay c .signBit cur (ctx.loaded .wrapper)))) t u a b) :
    AfterSign c s (finished u) := by
  let call := call_replay c .signBit cur (ctx.loaded .wrapper)
  let entered := sign_entered c cur valid
  let inv := signInvocation entered (ctx.advance call)
  have shape := enter_effect .signBit base s cur.pc cur.live (c.childCanonical .signBit)
  have lower : (component inv.cpu false).base = (affineY c.cpu).base := by
    change (signInput (signEntry s)).base + 0#64 = _
    rw [entered.input,BitVec.add_zero]
  have upper : (component inv.cpu true).base = (affineY c.cpu).base + 48#64 := by
    change (signInput (signEntry s)).base + 48#64 = _
    rw [entered.input]
  have value := path.result.word
  rw [lower,upper,signInvocation_cpu,entered.output] at value
  change (finished u).mem.readSize .q (signArea c.cpu).base =
    Crypto.BlsFp2SignBit.reference (readCoordinate (signEntry s) (affineY c.cpu).base).c0
      (readCoordinate (signEntry s) (affineY c.cpu).base).c1 at value
  rw [sign_y_kept c cur] at value
  have keep (p : Val) (wide : ¬(signFrame c.cpu).Contains p) (dst : ¬(signArea c.cpu).Contains p) :
      (finished u).mem.read p = s.mem.read p := by
    have safe : ¬(signScope (Callee.signBit.base base) inv.cpu).exclusive p := by
      rw [signInvocation_cpu]
      rintro (work | output)
      · have := Crypto.HMACSHA256.regionSlice_subset (frame c.cpu) 1168 344 1168 352 (frame_valid c)
          (by decide) (by decide) (by decide : 1168+352 ≤ 1784) p (by
            change (spill c.cpu 344).Contains p
            exact sign_own entered.top ▸ work)
        exact wide this
      · exact dst (entered.output ▸ output)
    have noLink : ¬(nestedLink c.cpu).Contains p := fun h => wide
      (Crypto.HMACSHA256.regionSlice_subset _ 1512 8 1168 352 (frame_valid c)
        (by decide) (by decide) (by decide : 1168+352 ≤ 1784) p h)
    exact (path.replay.keeps_unwritable p (fun w => safe (inv.permissions.write p w))).trans
      (nested_link_unchanged c (child := .signBit) cur p noLink)
  refine ⟨⟨path.result.link.trans entered.link, ?_, (path.result.saved 0).trans (shape.input.trans cur.input),
    (path.result.saved 1).trans (shape.output.trans cur.output),path.result.live⟩,
    (path.result.saved 2).trans shape.flags,value.trans spec,keep,?_⟩
  · change Crypto.BlsFp2SignBit.X86_64.StandardCall.stack (finished u) = stack c.cpu - 264#64
    rw [path.result.sp, show Crypto.BlsFp2SignBit.X86_64.StandardCall.stack inv.cpu = _ from entered.top]
    bv_omega
  · exact context_after c ctx (fun p away => keep p (fun h => away (.inr
      (regionSlice_inside _ 1168 352 (frame_valid c) (by decide : 1168+352 ≤ 1784) p h))) (fun h => away (.inr
      (regionSlice_inside _ 1712 8 (frame_valid c) (by decide : 1712+8 ≤ 1784) p h))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6800000 in
theorem sign_pair {base : Val} (a b : Invocation base) (pub : SamePublic a.cpu b.cpu) {s t : Cpu}
    (curA : Cursor base a.cpu s 173) (curB : Cursor base b.cpu t 173) (ctxA : Context a s) (ctxB : Context b t)
    (canA : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate s (affineY a.cpu).base))
    (canB : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate t (affineY b.cpu).base))
    (refA : Crypto.BlsFp2SignBit.reference (readCoordinate s (affineY a.cpu).base).c0
      (readCoordinate s (affineY a.cpu).base).c1 = signOf a.cpu)
    (refB : Crypto.BlsFp2SignBit.reference (readCoordinate t (affineY b.cpu).base).c0
      (readCoordinate t (affineY b.cpu).base).c1 = signOf b.cpu) :
    ∃ u v events, events.length ≤ 3 + Crypto.BlsFp2SignBit.X86_64.StandardCall.stepBound ∧
      LinkedReplay (leaves base) a.authority s events u ∧ LinkedReplay (leaves base) b.authority t events v ∧
      AfterSign a s u ∧ AfterSign b t v := by
  let callA := call_replay a .signBit curA (ctxA.loaded .wrapper)
  let callB := call_replay b .signBit curB (ctxB.loaded .wrapper)
  let eA := sign_entered a curA canA
  let eB := sign_entered b curB canB
  let invA := signInvocation eA (ctxA.advance callA)
  let invB := signInvocation eB (ctxB.advance callB)
  have sp : stack s = stack t := by rw [curA.stack,curB.stack,pub.stack]
  have shared : Crypto.BlsFp2SignBit.X86_64.StandardCall.SamePublic invA invB := by
    unfold Crypto.BlsFp2SignBit.X86_64.StandardCall.SamePublic
    rw [signInvocation_cpu,signInvocation_cpu,eA.input,eB.input,eA.output,eB.output]
    refine ⟨eA.top.trans ((congrArg (· - 272#64) pub.stack).trans eB.top.symm),?_,?_,eA.link.trans eB.link.symm⟩
    · rw [affine_y_eq,affine_y_eq,pub.stack]
    · rw [sign_area_eq,sign_area_eq,pub.stack]
  obtain ⟨u,w,loA,hiA,walkA⟩ := Crypto.BlsFp2SignBit.X86_64.StandardCall.native_path invA
  obtain ⟨v,z,loB,hiB,walkB⟩ := Crypto.BlsFp2SignBit.X86_64.StandardCall.native_path invB
  have trace := Crypto.BlsFp2SignBit.X86_64.StandardCall.public_trace shared walkA walkB
  have replayA := walkA.replay
  have replayB := walkB.replay
  rw [signInvocation_cpu,signInvocation_authority] at replayA replayB
  have wholeB := (lift_wrapper callB).append (lift_sign_bit replayB)
  rw [← trace,args_public .signBit (curB.pc.trans curA.pc.symm) curB.live curA.live,← sp] at wholeB
  refine ⟨_,_,_,?_,(lift_wrapper callA).append (lift_sign_bit replayA),wholeB,
    sign_result a curA ctxA canA refA walkA,sign_result b curB ctxB canB refB walkB⟩
  have edge (s : Cpu) : (wrapperEvents Callee.signBit.arguments s).length = 2 := rfl
  have bound := walkA.length_le
  simp only [List.length_append,List.length_singleton,edge]
  omega

end Crypto.BlsG2Compress.X86_64
