import Proofs.Ed25519PublicKey.X86ReboundEncoderResult
import Proofs.Ed25519PublicKey.X86ReboundEncodeSource

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess)
open Crypto.Ed25519.PublicKey (reference)

structure LateResources (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)
  rights : ScopedAuthority (publicKeyScope windows base s) auth
  pointMemory : PublicPointMemory windows base auth s
  pointLiteral : BasePointLoaded s (base + 7352#64)
  pointReadonly : ∀ j < 128, ¬auth.writable (base + 7352#64 + BitVec.ofNat 64 j)
  coefficient : PointCoefficientLiteral auth (imageBase windows base .pointAdd + 3840#64) s
  encoder : RootEncoderResources windows base auth s
  encoderText : loaded encodeImage (base + 4688#64) s

def reboundPointDone (expanded : Cpu) := mulReturned (pointCallEntry expanded)
def reboundEncoderEntry (expanded : Cpu) :=
  step (seedCall reboundEncodeDisplacement) (run publicKeyEncodeArgs (reboundPointDone expanded))
def reboundEncoderDone (windows : Bool) (base : Val) (expanded : Cpu) :=
  encodeReturned (imageBase windows base .pointEncode) (reboundEncoderEntry expanded)

theorem reboundLate_point {windows base auth s expanded seed es}
    (r : LateResources windows base auth s) (entry : PublicKeyEntryMemory base auth s)
    (view : PointCallResult base s expanded seed)
    (run : Replay windows base auth s es (pointCallEntry expanded)) :
    ReboundPointReference windows base auth s expanded seed :=
  reboundPoint_reference (reboundPointAdmission r.pointMemory entry view run) view run
    r.pointLiteral r.pointReadonly r.coefficient

theorem reboundLate_pointStack {windows base auth s expanded seed}
    (view : PointCallResult base s expanded seed)
    (native : ReboundPointReference windows base auth s expanded seed) :
    (reboundPointDone expanded).regs.get .rsp = s.regs.get .rsp - 248#64 := by
  have pos (p : Val) : p - 256#64 + 8#64 = p - 248#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  exact native.full.stack.trans ((congrArg (· + 8#64) view.stack).trans (pos _))

structure LateEncoder (windows : Bool) (base : Val) (auth : Authority) (root expanded : Cpu)
    (seed : Vector UInt8 32) : Prop where
  dispatch : ReboundEncodeDispatch windows base auth root (reboundEncoderEntry expanded)
  result : CallerEncoderResult windows base auth (reboundEncoderEntry expanded)
  reference : fieldAt (reboundEncoderDone windows base expanded) (root.regs.get .rsi) = reference seed

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem reboundLate_encoder {windows base auth root expanded seed es}
    (r : LateResources windows base auth root) (entry : PublicKeyEntryMemory base auth root)
    (view : PointCallResult base root expanded seed)
    (native : ReboundPointReference windows base auth root expanded seed)
    (run : Replay windows base auth root es (reboundPointDone expanded)) :
    let parent := reboundPointDone expanded
    let ready := X86.run publicKeyEncodeArgs parent
    LateEncoder windows base auth root expanded seed ∧
      Replay windows base auth parent (observeScalarCode publicKeyEncodeArgs parent ++
        [(ready.rip, seedCall reboundEncodeDisplacement, seedCallAccess ready)]) (reboundEncoderEntry expanded) := by
  let parent := reboundPointDone expanded
  let enc := reboundEncoderEntry expanded
  have code : Crypto.Poly1305.X86_64.CodeAuthority encodeImage (base + 4688#64) auth :=
    (rootEncoderOffset windows base).symm ▸ r.encoder.images.code
  obtain ⟨dispatch, _, _, branch⟩ := reboundPoint_enterEncoder entry native view run r.encoderText code
  have whole : LinkedPath windows base auth root enc := ⟨_, (run.append branch).toLinked⟩
  have body := rootEncoder_fromGeometry r.encoder entry r.geometry r.rights dispatch whole
  have pointEq := reboundEncoder_source (called := enc) rfl dispatch.source
    (native.full.linkedReturn.trans view.link) (reboundLate_pointStack view native) native.full.live code
  have point := (congrArg Crypto.Ed25519.PublicKey.PointWords.point pointEq).trans native.reference
  exact ⟨⟨dispatch, body, reboundEncoder_reference dispatch body point⟩, branch⟩

def reboundEncoderCallEvents (parent : Cpu) : List Event :=
  let ready := X86.run publicKeyEncodeArgs parent
  observeScalarCode publicKeyEncodeArgs parent ++
    [(ready.rip, seedCall reboundEncodeDisplacement, seedCallAccess ready)]

theorem reboundEncoderCall_public {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    reboundEncoderCallEvents s = reboundEncoderCallEvents t := by
  have l := reboundEncoderArgs_keeps s ls
  have r := reboundEncoderArgs_keeps t lt
  have source : observeScalarCode publicKeyEncodeArgs s = observeScalarCode publicKeyEncodeArgs t := by
    simp (config := {decide := true}) [observeScalarCode, publicKeyEncodeArgs, run,
      Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      step, Cpu.stopped, ls, lt, Cpu.setRip, Cpu.setReg, pc, wellFormed2, Operand.isMem,
      Crypto.X86_64.operandAccess]
  have stackAt := l.2.1.trans (stack.trans r.2.1.symm)
  have pcAt := l.2.2.1.trans ((congrArg (· + 8#64) pc).trans r.2.2.1.symm)
  simp only [reboundEncoderCallEvents, source, pcAt, seedCallAccess, stackAt]

end Crypto.Ed25519.PublicKey.X86_64.Rebound
