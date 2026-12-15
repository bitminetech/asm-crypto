import Proofs.BlsG1Compress.X86ToBytes
import Proofs.BlsG1Compress.X86PrefixTrace

namespace Crypto.BlsG1Compress.X86_64

local instance AfterBytesBaselineProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨false⟩

set_option maxRecDepth 20000

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority)
open Crypto.BlsFpMul.X86_64 (readLimbs)

local notation "bytesIn" => Crypto.BlsFpToBytes.X86_64.StandardCall.inputRegion
local notation "bytesOut" => Crypto.BlsFpToBytes.X86_64.StandardCall.outputRegion
local notation "bytesScope" => Crypto.BlsFpToBytes.X86_64.StandardCall.scope
local notation "bytesFinished" => Crypto.BlsFpToBytes.X86_64.StandardCall.finished

structure AfterBytes (base : Val) (origin before out : Cpu) : Prop where
  cursor : Cursor base origin out 111
  mask : out.regs.get .r12 = before.regs.get .r12
  encoding : (readLimbs out.mem (output origin).base).bytes.toList =
    (fieldBytes (Crypto.BlsG1Affine.decode (point origin)).toAffine.1).toList
  y : readLimbs out.mem (affineY origin).base = readLimbs before.mem (affineY origin).base
  saved : ∀ p, (savedArea origin).Contains p → out.mem.read p = before.mem.read p

set_option maxRecDepth 18000 in
theorem call_keeps {base : Val} (c : Invocation base) (child : Callee) {s : Cpu}
    (cur : Cursor base c.cpu s (child.offset - child.argumentBytes)) (p : Val) (apart : ¬(nestedLink c.cpu).Contains p) :
    (entered child s).mem.read p = s.mem.read p := by
  have en := enter_effect child base s cur.pc cur.live (c.childCanonical child)
  have dst : s.regs.get .rsp - 8#64 = (nestedLink c.cpu).base := by
    change stack s - 8#64 = _
    rw [nested_link_eq, cur.stack, BitVec.sub_sub]
    rfl
  rw [en.memory, dst]
  apply Crypto.X86_64.MemoryEffect.frame (.write .q (nestedLink c.cpu).base (child.resume base)) s.mem p
  intro covered
  apply apart
  obtain ⟨i, fits, rfl⟩ := covered
  exact caller_region_contains_offset _ (regionSlice_valid _ 1208 8 (frame_valid c)
    (by change 1208 + 8 ≤ 1384; decide)) _ fits

theorem affine_x_enter {base : Val} (c : Invocation base) {s : Cpu} (front : AfterAffine base c.cpu s) :
    readLimbs (toBytesEntry s).mem (affineX c.cpu).base = readLimbs s.mem (affineX c.cpu).base := by
  apply limbs_agree _ (regionSlice_valid _ 1216 48 (frame_valid c) (by change 1216 + 48 ≤ 1384; decide))
  intro p hit
  exact call_keeps c .toBytes front.cursor p (fun link => regionSlices_disjoint _ 1208 8 1216 48
    (frame_valid c) (by decide) (by change 1216 + 48 ≤ 1384; decide) p ⟨link, hit⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6800000 in
private theorem bytes_result {base : Val} (c : Invocation base) {s : Cpu} (front : AfterAffine base c.cpu s)
    {beforeEvents first middle last : List Event}
    (before : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu beforeEvents (toBytesEntry s))
    (run : Crypto.BlsFpToBytes.X86_64.StandardCall.Path (bytesInvocation c front before) first middle last) :
    AfterBytes base c.cpu s (bytesFinished (bytesInvocation c front before)) := by
  let inv := bytesInvocation c front before
  let out := bytesFinished inv
  have fact := inv.return_facts run.result
  have bytes := inv.encoded_bytes run.result
  have eq : inv.cpu = toBytesEntry s := bytesInvocation_cpu c front before
  obtain ⟨src, dst, top⟩ := bytes_args c front
  have body := front.cursor
  have en := enter_effect .toBytes base s body.pc body.live (c.childCanonical .toBytes)
  have ret := fact.pc
  have sp := fact.stack
  have reg := fact.saved
  rw [eq] at ret sp reg
  have matched := affine_words (point c.cpu) (readLimbs s.mem (affineX c.cpu).base).bytes
    (readLimbs s.mem (affineY c.cpu).base).bytes (by simpa only [Crypto.BlsFpNeg.ofLE_words] using front.pointValue)
  rw [eq, src, dst, affine_x_enter c front] at bytes
  refine ⟨⟨?_, ?_, (reg 0).trans (en.input.trans body.input), (reg 1).trans (en.output.trans body.output), fact.live⟩,
    (reg 2).trans en.flags, bytes.trans matched.2.2.1, ?_, ?_⟩
  · exact ret.trans (link_read .toBytes c body)
  · change out.regs.get .rsp = stack c.cpu - 168#64
    rw [sp, show Crypto.BlsFpCanonical.X86_64.StandardCall.stack (toBytesEntry s) = _ from top]
    bv_omega
  · apply limbs_agree _ (regionSlice_valid _ 1264 48 (frame_valid c) (by change 1264 + 48 ≤ 1384; decide))
    intro p hit
    have outsideOwned : ¬(Crypto.BlsFpToBytes.X86_64.StandardCall.ownedStack (toBytesEntry s)).Contains p := by
      rw [show Crypto.BlsFpToBytes.X86_64.StandardCall.ownedStack (toBytesEntry s) = _ from stack_280 _ _ top]
      intro nested
      exact regionSlices_disjoint _ 928 280 1264 48 (frame_valid c) (by decide) (by change 1264 + 48 ≤ 1384; decide) p ⟨nested, hit⟩
    have outsideOut : ¬(bytesOut (toBytesEntry s)).Contains p := by
      rw [dst]
      intro wrote
      exact c.stackOutput p ⟨regionSlice_inside _ 1264 48 (frame_valid c) (by change 1264 + 48 ≤ 1384; decide) p hit, wrote⟩
    have away : ¬ (bytesScope (Callee.toBytes.base base) inv.cpu).exclusive p := by
      rw [eq]
      exact fun wrote => wrote.elim outsideOwned outsideOut
    have intact := run.linked.keeps_unwritable p (fun w => away (inv.permissions.write p w))
    rw [eq] at intact
    exact intact.trans (call_keeps c .toBytes body p (fun link => regionSlices_disjoint _ 1208 8 1264 48
      (frame_valid c) (by decide) (by change 1264 + 48 ≤ 1384; decide) p ⟨link, hit⟩))

  · intro p hit
    have outsideOwned : ¬(Crypto.BlsFpToBytes.X86_64.StandardCall.ownedStack (toBytesEntry s)).Contains p := by
      rw [show Crypto.BlsFpToBytes.X86_64.StandardCall.ownedStack (toBytesEntry s) = _ from stack_280 _ _ top]
      intro nested
      exact regionSlices_disjoint _ 928 280 1336 48 (frame_valid c) (by decide) (by change 1336 + 48 ≤ 1384; decide) p ⟨nested, hit⟩
    have outsideOut : ¬(bytesOut (toBytesEntry s)).Contains p := by
      rw [dst]
      intro wrote
      exact c.stackOutput p ⟨Crypto.HMACSHA256.regionSlice_inside _ 1336 48 (frame_valid c)
        (by change 1336 + 48 ≤ 1384; decide) p hit, wrote⟩
    have away : ¬(bytesScope (Callee.toBytes.base base) inv.cpu).exclusive p := by
      rw [eq]
      exact fun wrote => wrote.elim outsideOwned outsideOut
    have intact := run.linked.keeps_unwritable p (fun w => away (inv.permissions.write p w))
    rw [eq] at intact
    exact intact.trans (call_keeps c .toBytes body p (fun link => regionSlices_disjoint _ 1208 8 1336 48
      (frame_valid c) (by decide) (by change 1336 + 48 ≤ 1384; decide) p ⟨link, hit⟩))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6800000 in
theorem bytes_pair {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : Cpu} {olderA olderB : List Event} (frontA : AfterAffine base a.cpu s) (frontB : AfterAffine base b.cpu t)
    (oldA : LinkedReplay (linked base (affineEntry a.cpu)) a.authority a.cpu olderA s)
    (oldB : LinkedReplay (linked base (affineEntry b.cpu)) b.authority b.cpu olderB t) :
    ∃ outA outB events call, events.length ≤ Crypto.BlsFpToBytes.X86_64.StandardCall.stepBound ∧
      LinkedReplay (linked base (affineEntry a.cpu)) a.authority a.cpu ((olderA ++ call) ++ events) outA ∧
      LinkedReplay (linked base (affineEntry b.cpu)) b.authority b.cpu ((olderB ++ call) ++ events) outB ∧
      AfterBytes base a.cpu s outA ∧ AfterBytes base b.cpu t outB ∧ call.length = 3 := by
  let addA := call_replay a .toBytes frontA.cursor (oldA.keeps_code (a.codeRights .wrapper) (a.loaded .wrapper))
  let addB := call_replay b .toBytes frontB.cursor (oldB.keeps_code (b.codeRights .wrapper) (b.loaded .wrapper))
  let fullA := oldA.append addA
  let fullB := oldB.append addB
  let invA := bytesInvocation a frontA fullA
  let invB := bytesInvocation b frontB fullB
  have curA := frontA.cursor
  have curB := frontB.cursor
  have stackSame : stack s = stack t := by rw [curA.stack, curB.stack, same.stack]
  have callSame : wrapperEvents Callee.toBytes.arguments s ++ [callEvent .toBytes base (stack s)] =
      wrapperEvents Callee.toBytes.arguments t ++ [callEvent .toBytes base (stack t)] := by
    rw [args_public _ (curA.pc.trans curB.pc.symm) curA.live curB.live, stackSame]
  have first := bytes_args a frontA
  have second := bytes_args b frontB
  have pub : Crypto.BlsFpToBytes.X86_64.StandardCall.SamePublic invA invB := by
    unfold Crypto.BlsFpToBytes.X86_64.StandardCall.SamePublic
    rw [bytesInvocation_cpu, bytesInvocation_cpu, first.1, second.1, first.2.1, second.2.1]
    refine ⟨?_, ?_, same.output, (link_read .toBytes a curA).trans (link_read .toBytes b curB).symm⟩
    · change stack (toBytesEntry s) = stack (toBytesEntry t)
      rw [first.2.2, second.2.2, same.stack]
    · rw [affine_x_eq, affine_x_eq, same.stack]
  obtain ⟨firstA, mulA, lastA, toA⟩ := invA.native_path
  obtain ⟨firstB, mulB, lastB, toB⟩ := invB.native_path
  have trace := Crypto.BlsFpToBytes.X86_64.StandardCall.public_trace pub toA toB
  have liftA := toA.linked
  have liftB := toB.linked
  rw [bytesInvocation_cpu, bytesInvocation_authority] at liftA liftB
  refine ⟨_, _, _, _, ?_, fullA.append (lift_to_bytes liftA), ?_, bytes_result a frontA fullA toA,
    bytes_result b frontB fullB toB, rfl⟩
  · have count (ops : List Instr) (s : Cpu) : (Crypto.HMACSHA256.X86_64.rangeEvents ops s).length = ops.length := by
      induction ops generalizing s with
      | nil => rfl
      | cons i tail ih => simp only [Crypto.HMACSHA256.X86_64.rangeEvents, List.length_cons, ih]
    simp only [Crypto.BlsFpToBytes.X86_64.StandardCall.events, List.length_append, List.length_singleton, count,
      toA.child.wrapper.event_count, toA.child.inner.event_count, toA.child.tail.event_count,
      Crypto.BlsFpToBytes.X86_64.StandardCall.stepBound, Crypto.BlsFpCanonical.X86_64.StandardCall.stepBound, Nat.le_refl]
  · rw [trace, callSame]
    exact fullB.append (lift_to_bytes liftB)

end Crypto.BlsG1Compress.X86_64
