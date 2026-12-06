import Proofs.Ed25519PublicKey.X86LinkedFieldTrace
import Proofs.Ed25519PublicKey.X86PointFieldEffect
import Proofs.Ed25519PublicKey.X86PointSelectTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation PointCall DataArg FieldOperation)
open Crypto.SHA512Block.X86_64 (seedDecode seedCall seedCallAccess MachineSeedAccess)

private theorem pointArgs_shape (call : PointCall) :
    pointArgs call =
      [prepareAddress call.destination .rdi, prepareAddress call.left .rsi, rightMove call] := rfl

private theorem address_hasNoAccess (slot : DataArg) (r : GPR) (s : Cpu) :
    localAccesses s (prepareAddress slot r) = some [] := by
  cases slot with
  | stack n => rfl
  | result n => cases n <;> rfl

private theorem right_hasNoAccess (call : PointCall) (s : Cpu) :
    localAccesses s (rightMove call) = some [] := by
  cases h : call.right with
  | data arg => simpa only [rightMove, h] using address_hasNoAccess arg .rdx s
  | twiceCoefficient => simp [rightMove, h, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

private theorem pointArgsEvents (call : PointCall) (s : Cpu) (live : s.ms = none) :
    observeScalarCode (pointArgs call) s =
      [(s.rip, prepareAddress call.destination .rdi, []),
        (s.rip + BitVec.ofNat 64 (prepareAddress call.destination .rdi).len,
          prepareAddress call.left .rsi, []),
        (s.rip + BitVec.ofNat 64 (prepareAddress call.destination .rdi).len +
          BitVec.ofNat 64 (prepareAddress call.left .rsi).len, rightMove call, [])] := by
  let a := step (prepareAddress call.destination .rdi) s
  let b := step (prepareAddress call.left .rsi) a
  have first := address_effect s call.destination 0 live
  have liveA : a.ms = none := (congrArg Cpu.ms first).trans live
  have second := address_effect a call.left 1 liveA
  have pcA : a.rip = s.rip + BitVec.ofNat 64 (prepareAddress call.destination .rdi).len := congrArg Cpu.rip first
  have pcB : b.rip = a.rip + BitVec.ofNat 64 (prepareAddress call.left .rsi).len := congrArg Cpu.rip second
  rw [pointArgs_shape]
  change [(s.rip, _, (localAccesses s (prepareAddress call.destination .rdi)).getD []),
      (a.rip, _, (localAccesses a (prepareAddress call.left .rsi)).getD []),
      (b.rip, _, (localAccesses b (rightMove call)).getD [])] = _
  rw [address_hasNoAccess, address_hasNoAccess, right_hasNoAccess, pcB, pcA]
  rfl

private theorem pointArgs_live {op i base authority s} (place : PointCallAccess op i base authority s) :
    s.ms = none := by
  have ready := place.args
  rw [pointArgs_shape] at ready
  cases ready with
  | next first _ => exact first.live

private theorem fieldArgument_agrees {s t : Cpu} (sp : s.regs.get .rsp = t.regs.get .rsp)
    (buf : s.regs.get .rbx = t.regs.get .rbx) (arg : DataArg) :
    fieldArgument arg s = fieldArgument arg t := by cases arg <;> simp [fieldArgument, sp, buf]

private theorem rightArgument_agrees {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (buf : s.regs.get .rbx = t.regs.get .rbx) (call : PointCall) : rightArgument call s = rightArgument call t := by
  cases h : call.right with
  | data arg => simpa only [rightArgument, h] using fieldArgument_agrees sp buf arg
  | twiceCoefficient => simp [rightArgument, h, pc]

private theorem callEvents (disp : Val) {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ([(s.rip, seedCall disp, seedCallAccess s)] : List Event) = [(t.rip, seedCall disp, seedCallAccess t)] := by
  rw [pc]
  simp [seedCallAccess, sp]

set_option maxRecDepth 8192 in
theorem pointCall_linkedTracePublic_count {windows base authS authT s t} (op : PointOperation)
    (i : Fin (pointCallList op).length)
    (a : PointCallAccess op i (imageBase windows base (pointRoutine op)) authS s)
    (b : PointCallAccess op i (imageBase windows base (pointRoutine op)) authT t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (buf : s.regs.get .rbx = t.regs.get .rbx) :
    ∃ events, LinkedReplay windows base authS s events (fieldCallReturned op i s) ∧
      LinkedReplay windows base authT t events (fieldCallReturned op i t) ∧ events.length ≤ 4096 := by
  let address := imageBase windows base (pointRoutine op)
  let call := callAt op i
  let delta := callDelta op i
  let siteS := fieldCallSiteCpu op i s
  let siteT := fieldCallSiteCpu op i t
  have liveS := pointArgs_live a
  have liveT := pointArgs_live b
  have argsS := scalarAccessTrace a.args
  have argsT := scalarAccessTrace b.args
  have sameArguments : observeScalarCode (pointArgs call) s = observeScalarCode (pointArgs call) t := by
    rw [pointArgsEvents call s liveS, pointArgsEvents call t liveT, pc]
  have beforeS := LinkedReplay.fromScalar (pointFetch windows base op) argsS
  have beforeT := LinkedReplay.fromScalar (pointFetch windows base op) argsT
  have linkS := (pointCall_replays op i address authS s a).branch
  have linkT := (pointCall_replays op i address authT t b).branch
  have fetchS := (pointFetch windows base op siteS).symm.trans linkS.fetched
  have fetchT := (pointFetch windows base op siteT).symm.trans linkT.fetched
  have branchS : LinkedReplay windows base authS siteS [(siteS.rip, seedCall delta, seedCallAccess siteS)]
      (fieldCalled op i s) := .step (pointRoutine op) fetchS (.direct delta linkS.live) linkS.grant (.nil _)
  have branchT : LinkedReplay windows base authT siteT [(siteT.rip, seedCall delta, seedCallAccess siteT)]
      (fieldCalled op i t) := .step (pointRoutine op) fetchT (.direct delta linkT.live) linkT.grant (.nil _)
  have av := pointArgs_effect call s liveS
  have bv := pointArgs_effect call t liveT
  have siteSP : siteS.regs.get .rsp = siteT.regs.get .rsp := av.stack.trans (sp.trans bv.stack.symm)
  have sitePC : siteS.rip = siteT.rip := a.branch.site.trans b.branch.site.symm
  have sameCall := callEvents delta sitePC siteSP
  have av' := pointCalled_effect liveS a
  have bv' := pointCalled_effect liveT b
  have common : FieldPublicAddresses (fieldCalled op i s) (fieldCalled op i t) :=
    ⟨av'.stack.trans ((congrArg (· - 8#64) sp).trans bv'.stack.symm),
      av'.left.trans ((fieldArgument_agrees sp buf call.left).trans bv'.left.symm),
      av'.right.trans ((rightArgument_agrees pc sp buf call).trans bv'.right.symm),
      av'.dst.trans ((fieldArgument_agrees sp buf call.destination).trans bv'.dst.symm)⟩
  have fieldS := a.field
  have fieldT := b.field
  rw [show address + BitVec.ofNat 64 (fieldTarget op call.operation) = _ from fieldOffset windows base op call.operation]
    at fieldS fieldT
  obtain ⟨bodyEvents, bodyS, bodyT, fieldCount⟩ := field_linkedTracePublic_count call.operation fieldS fieldT common
  let events := (observeScalarCode (pointArgs call) s ++ [(siteS.rip, seedCall delta, seedCallAccess siteS)]) ++ bodyEvents
  have runS : LinkedReplay windows base authS s events (fieldCallReturned op i s) :=
    (beforeS.append branchS).append bodyS
  have runT : LinkedReplay windows base authT t events (fieldCallReturned op i t) :=
    ((sameArguments.symm ▸ beforeT).append (sameCall.symm ▸ branchT)).append bodyT
  refine ⟨events, runS, runT, ?_⟩
  unfold events
  have setup : (observeScalarCode (pointArgs call) s).length = 3 := by rw [pointArgs_shape]; rfl
  have limit : ∀ f : FieldOperation, (fieldOperations f).length ≤ 4092 := by
    intro f
    cases f <;> decide +kernel
  simp only [List.length_append, setup, List.length_cons, List.length_nil, fieldCount]
  have leaf := limit call.operation
  omega

set_option maxRecDepth 8192 in
theorem pointCall_linkedTracePublic {windows base authS authT s t} (op : PointOperation)
    (i : Fin (pointCallList op).length)
    (a : PointCallAccess op i (imageBase windows base (pointRoutine op)) authS s)
    (b : PointCallAccess op i (imageBase windows base (pointRoutine op)) authT t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (buf : s.regs.get .rbx = t.regs.get .rbx) :
    ∃ events, LinkedReplay windows base authS s events (fieldCallReturned op i s) ∧
      LinkedReplay windows base authT t events (fieldCallReturned op i t) := by
  obtain ⟨events, ps, pt, _⟩ := pointCall_linkedTracePublic_count op i a b pc sp buf
  exact ⟨events, ps, pt⟩

end Crypto.Ed25519.PublicKey.X86_64
