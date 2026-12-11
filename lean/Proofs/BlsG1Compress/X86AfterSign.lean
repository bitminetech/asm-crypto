import Proofs.BlsG1Compress.X86SignBit

namespace Crypto.BlsG1Compress.X86_64

local instance AfterSignBaselineProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨false⟩

set_option maxRecDepth 20000

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.BlsFpMul.X86_64 (readLimbs)

local notation "signIn" => Crypto.BlsFpSignBit.X86_64.StandardCall.inputRegion
local notation "signOut" => Crypto.BlsFpSignBit.X86_64.StandardCall.outputRegion
local notation "signScope" => Crypto.BlsFpSignBit.X86_64.StandardCall.scope
local notation "signFinished" => Crypto.BlsFpSignBit.X86_64.StandardCall.finished

structure AfterSign (base : Val) (origin before out : Cpu) : Prop where
  cursor : Cursor base origin out 126
  mask : out.regs.get .r12 = before.regs.get .r12
  encoding : (readLimbs out.mem (output origin).base).bytes.toList =
    (fieldBytes (Crypto.BlsG1Affine.decode (point origin)).toAffine.1).toList
  sign : out.mem.readSize .q (signArea origin).base = BitVec.ofNat 64
    (EthLib.Cryptography.Bls.Fp.signBit (Crypto.BlsG1Affine.decode (point origin)).toAffine.2).toNat
  saved : ∀ p, (savedArea origin).Contains p → out.mem.read p = before.mem.read p

theorem y_into_sign {base : Val} (c : Invocation base) {before s : Cpu} (front : AfterBytes base c.cpu before s) :
    readLimbs (signBitEntry s).mem (affineY c.cpu).base = readLimbs before.mem (affineY c.cpu).base := by
  calc
    _ = readLimbs s.mem (affineY c.cpu).base := by
      apply limbs_agree _ (regionSlice_valid _ 1264 48 (frame_valid c) (by change 1264 + 48 ≤ 1384; decide))
      intro p hit
      exact call_keeps c .signBit front.cursor p (fun link => regionSlices_disjoint _ 1208 8 1264 48
        (frame_valid c) (by decide) (by change 1264 + 48 ≤ 1384; decide) p ⟨link, hit⟩)
    _ = _ := front.y

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6800000 in
private theorem sign_result {base : Val} (c : Invocation base) {prior s : Cpu}
    (affine : AfterAffine base c.cpu prior) (front : AfterBytes base c.cpu prior s)
    (canonical : (readLimbs s.mem (affineY c.cpu).base).value < Crypto.BlsFpNeg.modulus)
    {beforeEvents first middle last : List Event}
    (before : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu beforeEvents (signBitEntry s))
    (run : Crypto.BlsFpSignBit.X86_64.StandardCall.Path (signInvocation c front canonical before) first middle last) :
    AfterSign base c.cpu s (signFinished (signInvocation c front canonical before)) := by
  let inv := signInvocation c front canonical before
  let out := signFinished inv
  have fact := inv.return_facts run.result
  have sign := inv.signed_word run.result
  have eq : inv.cpu = signBitEntry s := signInvocation_cpu c front canonical before
  obtain ⟨src, dst, top⟩ := sign_args c front
  have body := front.cursor
  have en := enter_effect .signBit base s body.pc body.live (c.childCanonical .signBit)
  have ret := fact.pc
  have sp := fact.stack
  have saved := fact.saved
  rw [eq] at ret sp saved
  have matching := affine_words (point c.cpu) (readLimbs prior.mem (affineX c.cpu).base).bytes
    (readLimbs prior.mem (affineY c.cpu).base).bytes (by simpa only [Crypto.BlsFpNeg.ofLE_words] using affine.pointValue)
  rw [eq, src, dst] at sign
  change (signFinished inv).mem.readSize .q (signArea c.cpu).base =
    Crypto.BlsFpSignBit.reference (readLimbs (signBitEntry s).mem (affineY c.cpu).base).bytes at sign
  rw [y_into_sign c front] at sign
  have preserves (p : Val) (outsideFrame : ¬(Crypto.BlsFpSignBit.X86_64.StandardCall.ownedStack (signBitEntry s)).Contains p)
      (outsideResult : ¬(signOut (signBitEntry s)).Contains p) (outsideLink : ¬(nestedLink c.cpu).Contains p) :
      out.mem.read p = s.mem.read p := by
    have away : ¬(signScope (Callee.signBit.base base) inv.cpu).exclusive p := by
      rw [eq]
      exact fun wrote => wrote.elim outsideFrame outsideResult
    have intact := run.linked.keeps_unwritable p (fun w => away (inv.permissions.write p w))
    rw [eq] at intact
    exact intact.trans (call_keeps c .signBit body p outsideLink)
  refine ⟨⟨?_, ?_, (saved 0).trans (en.input.trans body.input), (saved 1).trans (en.output.trans body.output), fact.live⟩,
    (saved 2).trans en.flags, ?_, sign.trans matching.2.2.2, ?_⟩
  · exact ret.trans (link_read .signBit c body)
  · change out.regs.get .rsp = stack c.cpu - 168#64
    rw [sp, show Crypto.BlsFpCanonical.X86_64.StandardCall.stack (signBitEntry s) = _ from top]
    bv_omega
  · have encoded : readLimbs out.mem (output c.cpu).base = readLimbs s.mem (output c.cpu).base := by
      apply limbs_agree _ c.validOutput
      intro p hit
      apply preserves p
      · rw [show Crypto.BlsFpSignBit.X86_64.StandardCall.ownedStack (signBitEntry s) = _ from stack_280 _ _ top]
        exact fun h => c.stackOutput p ⟨regionSlice_inside _ 928 280 (frame_valid c)
          (by change 928 + 280 ≤ 1384; decide) p h, hit⟩
      · rw [dst]
        exact fun h => c.stackOutput p ⟨regionSlice_inside _ 1312 8 (frame_valid c)
          (by change 1312 + 8 ≤ 1384; decide) p h, hit⟩
      · exact fun h => c.stackOutput p ⟨regionSlice_inside _ 1208 8 (frame_valid c)
          (by change 1208 + 8 ≤ 1384; decide) p h, hit⟩
    rw [encoded, front.encoding]
  · intro p hit
    apply preserves p
    · rw [show Crypto.BlsFpSignBit.X86_64.StandardCall.ownedStack (signBitEntry s) = _ from stack_280 _ _ top]
      exact fun h => regionSlices_disjoint _ 928 280 1336 48 (frame_valid c) (by decide)
        (by change 1336 + 48 ≤ 1384; decide) p ⟨h, hit⟩
    · rw [dst]
      exact fun h => regionSlices_disjoint _ 1312 8 1336 48 (frame_valid c) (by decide)
        (by change 1336 + 48 ≤ 1384; decide) p ⟨h, hit⟩
    · exact fun h => regionSlices_disjoint _ 1208 8 1336 48 (frame_valid c) (by decide)
        (by change 1336 + 48 ≤ 1384; decide) p ⟨h, hit⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem sign_pair {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {priorA priorB s t : Cpu} {olderA olderB : List Event} (affA : AfterAffine base a.cpu priorA) (affB : AfterAffine base b.cpu priorB)
    (frontA : AfterBytes base a.cpu priorA s) (frontB : AfterBytes base b.cpu priorB t)
    (oldA : LinkedReplay (linked base (affineEntry a.cpu)) a.authority a.cpu olderA s)
    (oldB : LinkedReplay (linked base (affineEntry b.cpu)) b.authority b.cpu olderB t) :
    ∃ outA outB events call, events.length ≤ Crypto.BlsFpSignBit.X86_64.StandardCall.stepBound ∧
      LinkedReplay (linked base (affineEntry a.cpu)) a.authority a.cpu ((olderA ++ call) ++ events) outA ∧
      LinkedReplay (linked base (affineEntry b.cpu)) b.authority b.cpu ((olderB ++ call) ++ events) outB ∧
      AfterSign base a.cpu s outA ∧ AfterSign base b.cpu t outB ∧ call.length = 3 := by
  let addA := call_replay a .signBit frontA.cursor (oldA.keeps_code (a.codeRights .wrapper) (a.loaded .wrapper))
  let addB := call_replay b .signBit frontB.cursor (oldB.keeps_code (b.codeRights .wrapper) (b.loaded .wrapper))
  let fullA := oldA.append addA
  let fullB := oldB.append addB
  have canonicalA : (readLimbs s.mem (affineY a.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [frontA.y]; exact (fields_valid a affA.pointValue).2
  have canonicalB : (readLimbs t.mem (affineY b.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [frontB.y]; exact (fields_valid b affB.pointValue).2
  let invA := signInvocation a frontA canonicalA fullA
  let invB := signInvocation b frontB canonicalB fullB
  have curA := frontA.cursor
  have curB := frontB.cursor
  have stackSame : stack s = stack t := by rw [curA.stack, curB.stack, same.stack]
  have callSame : wrapperEvents Callee.signBit.arguments s ++ [callEvent .signBit base (stack s)] =
      wrapperEvents Callee.signBit.arguments t ++ [callEvent .signBit base (stack t)] := by
    rw [args_public _ (curA.pc.trans curB.pc.symm) curA.live curB.live, stackSame]
  have first := sign_args a frontA
  have second := sign_args b frontB
  have pub : Crypto.BlsFpSignBit.X86_64.StandardCall.SamePublic invA invB := by
    unfold Crypto.BlsFpSignBit.X86_64.StandardCall.SamePublic
    rw [signInvocation_cpu, signInvocation_cpu, first.1, second.1, first.2.1, second.2.1]
    refine ⟨?_, ?_, ?_, (link_read .signBit a curA).trans (link_read .signBit b curB).symm⟩
    · change stack (signBitEntry s) = stack (signBitEntry t)
      rw [first.2.2, second.2.2, same.stack]
    · simp only [affine_y_eq, same.stack]
    · simp only [sign_area_eq, same.stack]
  obtain ⟨firstA, mulA, lastA, sigA⟩ := invA.native_path
  obtain ⟨firstB, mulB, lastB, sigB⟩ := invB.native_path
  have trace := Crypto.BlsFpSignBit.X86_64.StandardCall.public_trace pub sigA sigB
  have liftA := sigA.linked
  have liftB := sigB.linked
  rw [signInvocation_cpu, signInvocation_authority] at liftA liftB
  refine ⟨_, _, _, _, ?_, fullA.append (lift_sign_bit liftA), ?_, sign_result a affA frontA canonicalA fullA sigA,
    sign_result b affB frontB canonicalB fullB sigB, rfl⟩
  · have count (ops : List Instr) (s : Cpu) : (Crypto.HMACSHA256.X86_64.rangeEvents ops s).length = ops.length := by
      induction ops generalizing s with
      | nil => rfl
      | cons i tail ih => simp only [Crypto.HMACSHA256.X86_64.rangeEvents, List.length_cons, ih]
    simp only [Crypto.BlsFpSignBit.X86_64.StandardCall.events, List.length_append, List.length_singleton, count,
      sigA.child.wrapper.event_count, sigA.child.inner.event_count, sigA.child.tail.event_count,
      Crypto.BlsFpSignBit.X86_64.StandardCall.stepBound, Crypto.BlsFpCanonical.X86_64.StandardCall.stepBound, Nat.le_refl]
  · rw [trace, callSame]
    exact fullB.append (lift_sign_bit liftB)

end Crypto.BlsG1Compress.X86_64
