import Proofs.Ed25519PublicKey.X86EncodeOutputPublicTrace
import Proofs.Ed25519PublicKey.X86EncodeReference
import Proofs.Ed25519PublicKey.X86LinkedFieldTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.SHA512Block.X86_64 (blockObservation seedReplay_matched)

private theorem freeze_linkedTracePublic {windows base a b s t}
    (ps : FreezePlacement (imageBase windows base .fieldFreeze) a s)
    (pt : FreezePlacement (imageBase windows base .fieldFreeze) b t)
    (same : Crypto.Ed25519.Freeze.X86_64.SameAddress s t) :
    ∃ events,
      LinkedReplay windows base a s events (execute Crypto.Ed25519.Freeze.X86_64.program s) ∧
      LinkedReplay windows base b t events (execute Crypto.Ed25519.Freeze.X86_64.program t) ∧
      events.length = Crypto.Ed25519.Freeze.X86_64.program.length := by
  have code : freezeImage = Crypto.Ed25519.Freeze.x86Instructions := fieldImages_checked.2.2.2
  have ls := ps.loaded
  have lt := pt.loaded
  rw [code] at ls lt
  obtain ⟨_, _, fs⟩ := Crypto.Ed25519.Freeze.X86_64.path ps.pc ls ps.running ps.grants ps.wx
  obtain ⟨_, _, ft⟩ := Crypto.Ed25519.Freeze.X86_64.path pt.pc lt pt.running pt.grants pt.wx
  have trace := Crypto.Ed25519.Freeze.X86_64.public_trace fs ft ps.running pt.running same
  have attach {auth start out ops events} (p : Crypto.Ed25519.Freeze.X86_64.Replay
      Crypto.Ed25519.Freeze.x86Instructions (imageBase windows base .fieldFreeze) auth start ops events out) :
      LinkedReplay windows base auth start events out := by
    rw [← code] at p
    exact LinkedReplay.fromFreeze (routine := .fieldFreeze) (fun _ => rfl) p
  exact ⟨_, attach fs.full, trace.symm ▸ attach ft.full, fs.full.event_count⟩

structure EncoderPublicMatch (base : Val) (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  powerCall : EncodeCallPublicMatch .power (encodeSaved s) (encodeSaved t)
  power : PowerCallerPublicMatch (base + 1312#64) (encPowerEntry s) (encPowerEntry t)
  affineXCall : EncodeCallPublicMatch .affineX (encodePowered base s) (encodePowered base t)
  affineX : FieldPublicAddresses (encXEntry base s) (encXEntry base t)
  affineYCall : EncodeCallPublicMatch .affineY (encodeX base s) (encodeX base t)
  affineY : FieldPublicAddresses (encYEntry base s) (encYEntry base t)
  freezeXCall : EncodeCallPublicMatch .freezeX (encodeY base s) (encodeY base t)
  freezeX : Crypto.Ed25519.Freeze.X86_64.SameAddress (encFreezeXEntry base s) (encFreezeXEntry base t)
  freezeYCall : EncodeCallPublicMatch .freezeY (encodeFrozenX base s) (encodeFrozenX base t)
  freezeY : Crypto.Ed25519.Freeze.X86_64.SameAddress (encFreezeYEntry base s) (encFreezeYEntry base t)
  finish : EncodeFinishPublicMatch base s t

private theorem access_live {base auth s i tail} (p : EncodeAccess base auth s (i :: tail)) :
    s.ms = none := by cases p with | next first _ => exact first.live

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem encoder_linkedTracePublic_count {windows base a b s t}
    (ps : EncodePlacement (imageBase windows base .pointEncode) a s)
    (pt : EncodePlacement (imageBase windows base .pointEncode) b t)
    (ms : EncodeReferencePlacement (imageBase windows base .pointEncode) s)
    (mt : EncodeReferencePlacement (imageBase windows base .pointEncode) t)
    (same : EncoderPublicMatch (imageBase windows base .pointEncode) s t) :
    ∃ events, LinkedReplay windows base a s events (encodeReturned (imageBase windows base .pointEncode) s) ∧
      LinkedReplay windows base b t events (encodeReturned (imageBase windows base .pointEncode) t) ∧ events.length ≤ 255 * 8256 + 32768 := by
  let code := imageBase windows base .pointEncode
  have offsets := encodingOffsets windows base
  have save : blockObservation encodeSave s = blockObservation encodeSave t := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerEnter_tracePublic 104 4 same.pc same.sp (access_live ps.save) (access_live pt.save)
  obtain ⟨_, saveS, saveT⟩ := seedReplay_matched ps.save pt.save save
  obtain ⟨_, powerCallS, powerCallT, powerCallCount⟩ := encodeCall_linkedTracePublic_count ps.power pt.power same.powerCall
  have powS : PowerPlacement (code + 1312#64) a (encPowerEntry s) := ps.power.callee
  have powT : PowerPlacement (code + 1312#64) b (encPowerEntry t) := pt.power.callee
  have mathS := ms.power.math
  have mathT := mt.power.math
  have powerSame := same.power
  have powerOffset : code + 1312#64 = imageBase windows base .fieldPower := offsets.2.1
  rw [powerOffset] at powS powT mathS mathT powerSame
  obtain ⟨_, powerS, powerT, powerCount⟩ := power_linkedTracePublic_count powS powT mathS mathT powerSame
  rw [← powerOffset] at powerS powerT
  obtain ⟨_, xCallS, xCallT, xCallCount⟩ := encodeCall_linkedTracePublic_count ps.affineX pt.affineX same.affineXCall
  have xS : FieldPlacement .mul (code + 1680#64) a (encXEntry code s) := ps.affineX.callee
  have xT : FieldPlacement .mul (code + 1680#64) b (encXEntry code t) := pt.affineX.callee
  have mulOffset : code + 1680#64 = imageBase windows base .fieldMul := offsets.2.2.1
  rw [mulOffset] at xS xT
  obtain ⟨_, mulXS, mulXT, mulXCount⟩ := field_linkedTracePublic_count .mul xS xT same.affineX
  obtain ⟨_, yCallS, yCallT, yCallCount⟩ := encodeCall_linkedTracePublic_count ps.affineY pt.affineY same.affineYCall
  have yS : FieldPlacement .mul (code + 1680#64) a (encYEntry code s) := ps.affineY.callee
  have yT : FieldPlacement .mul (code + 1680#64) b (encYEntry code t) := pt.affineY.callee
  rw [mulOffset] at yS yT
  obtain ⟨_, mulYS, mulYT, mulYCount⟩ := field_linkedTracePublic_count .mul yS yT same.affineY
  obtain ⟨_, fxCallS, fxCallT, fxCallCount⟩ := encodeCall_linkedTracePublic_count ps.freezeX pt.freezeX same.freezeXCall
  have fxS : FreezePlacement (code + 1536#64) a (encFreezeXEntry code s) := ps.freezeX.callee
  have fxT : FreezePlacement (code + 1536#64) b (encFreezeXEntry code t) := pt.freezeX.callee
  have freezeOffset : code + 1536#64 = imageBase windows base .fieldFreeze := offsets.2.2.2.1
  rw [freezeOffset] at fxS fxT
  obtain ⟨_, freezeXS, freezeXT, freezeXCount⟩ := freeze_linkedTracePublic fxS fxT same.freezeX
  obtain ⟨_, fyCallS, fyCallT, fyCallCount⟩ := encodeCall_linkedTracePublic_count ps.freezeY pt.freezeY same.freezeYCall
  have fyS : FreezePlacement (code + 1536#64) a (encFreezeYEntry code s) := ps.freezeY.callee
  have fyT : FreezePlacement (code + 1536#64) b (encFreezeYEntry code t) := pt.freezeY.callee
  rw [freezeOffset] at fyS fyT
  obtain ⟨_, freezeYS, freezeYT, freezeYCount⟩ := freeze_linkedTracePublic fyS fyT same.freezeY
  obtain ⟨_, finishS, finishT, finishCount⟩ := encodeOutput_linkedTracePublic_count ps pt same.finish
  have firstS := LinkedReplay.fromScalar (routine := .pointEncode) (fun _ => rfl) saveS
  have firstT := LinkedReplay.fromScalar (routine := .pointEncode) (fun _ => rfl) saveT
  have expandS := (firstS.append powerCallS).append powerS
  have expandT := (firstT.append powerCallT).append powerT
  have affineS := ((expandS.append xCallS).append mulXS).append (yCallS.append mulYS)
  have affineT := ((expandT.append xCallT).append mulXT).append (yCallT.append mulYT)
  have frozeS := ((affineS.append fxCallS).append freezeXS).append (fyCallS.append freezeYS)
  have frozeT := ((affineT.append fxCallT).append freezeXT).append (fyCallT.append freezeYT)
  refine ⟨_, frozeS.append finishS, frozeT.append finishT, ?_⟩
  have mulBound : (fieldOperations .mul).length ≤ 4096 := by decide +kernel
  have freezeBound : Crypto.Ed25519.Freeze.X86_64.program.length ≤ 4096 := by decide +kernel
  have saveBound : encodeSave.length ≤ 16 := by decide +kernel
  simp only [List.length_append, saveS.event_count]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem encoder_linkedTracePublic {windows base a b s t}
    (ps : EncodePlacement (imageBase windows base .pointEncode) a s)
    (pt : EncodePlacement (imageBase windows base .pointEncode) b t)
    (ms : EncodeReferencePlacement (imageBase windows base .pointEncode) s)
    (mt : EncodeReferencePlacement (imageBase windows base .pointEncode) t)
    (same : EncoderPublicMatch (imageBase windows base .pointEncode) s t) :
    ∃ events, LinkedReplay windows base a s events (encodeReturned (imageBase windows base .pointEncode) s) ∧
      LinkedReplay windows base b t events (encodeReturned (imageBase windows base .pointEncode) t) := by
  obtain ⟨events, ps', pt', _⟩ := encoder_linkedTracePublic_count ps pt ms mt same
  exact ⟨events, ps', pt'⟩

end Crypto.Ed25519.PublicKey.X86_64
