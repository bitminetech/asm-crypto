import Proofs.Ed25519PublicKey.X86PublicKeyBoundaryTrace
import Proofs.Ed25519PublicKey.X86ExpandPublicTrace
import Proofs.Ed25519PublicKey.X86PointMulPublicTrace
import Proofs.Ed25519PublicKey.X86EncoderPublicTrace
import Proofs.Ed25519PublicKey.X86ScheduledLocalResult

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey (reference basePoint)
open Crypto.X86_64 (Environment platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

structure BoundaryPublicMatch (s t : Cpu) : Prop where
  liveS : s.ms = none
  liveT : t.ms = none
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp

structure MulCallerPublicMatch (s t : Cpu) : Prop where
  state : BoundaryPublicMatch s t
  table : s.regs.get .rdx = t.regs.get .rdx
  output : s.regs.get .rdi = t.regs.get .rdi
  scalar : ∀ i < 256, (mulAdded (mulPrefix s i)).regs.get .rbp = (mulAdded (mulPrefix t i)).regs.get .rbp

structure PublicKeyBoundaryMatch (windows : Bool) (base : Val) (s t : Cpu) : Prop where
  startS : s.rip = base
  startT : t.rip = base
  stack : s.regs.get .rsp = t.regs.get .rsp
  liveS : s.ms = none
  liveT : t.ms = none
  expandCanonical : canonical (base + 1040#64) = true
  expand : ExpandPublicMatch windows (publicExpandEntry s) (publicExpandEntry t)
  expanded : BoundaryPublicMatch (publicExpanded windows s) (publicExpanded windows t)
  mul : MulCallerPublicMatch (publicMultiplyEntry windows s) (publicMultiplyEntry windows t)
  multiplied : BoundaryPublicMatch (publicMultiplied windows s) (publicMultiplied windows t)
  encoder : EncoderPublicMatch (base + 4688#64) (publicEncodeEntry windows s) (publicEncodeEntry windows t)
  encoded : BoundaryPublicMatch (publicEncoded windows base s) (publicEncoded windows base t)

private def mulReference {windows base auth s seed}
    (p : PublicKeyPlacement windows base auth s) (data : PublicKeyReferencePlacement windows base auth s seed) :
    MulReferencePlacement auth (publicMultiplyEntry windows s) basePoint (signingScalar seed) :=
  ⟨data.initial, data.mulData, data.counter, fun i h => expandedBit p data i h⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem publicKey_linkedTracePublic {windows base a b s t seedS seedT}
    (ps : PublicKeyPlacement windows base a s) (pt : PublicKeyPlacement windows base b t)
    (ds : PublicKeyReferencePlacement windows base a s seedS)
    (dt : PublicKeyReferencePlacement windows base b t seedT)
    (same : PublicKeyBoundaryMatch windows base s t) :
    ∃ es, LinkedReplay windows base a s es (publicKeyReturned windows base s) ∧
      LinkedReplay windows base b t es (publicKeyReturned windows base t) := by
  obtain ⟨_, callExpandS, callExpandT⟩ := publicKey_expandCall_linkedTracePublic ps pt
    same.startS same.startT same.stack same.liveS same.liveT same.expandCanonical
  have expandOffset := (expandOffsets windows base).1
  have expandS := ps.expand
  have expandT := pt.expand
  rw [expandOffset] at expandS expandT
  obtain ⟨_, runExpandS, runExpandT⟩ := expand_linkedTracePublic expandS expandT same.expand
  obtain ⟨_, callMulS, callMulT⟩ := publicKey_multiplyCall_linkedTracePublic ps pt
    same.expanded.pc same.expanded.stack same.expanded.liveS same.expanded.liveT
  have mulOffset := (multiplyOffsets windows base).1
  have mulS := ps.multiply
  have mulT := pt.multiply
  rw [mulOffset] at mulS mulT
  obtain ⟨_, runMulS, runMulT⟩ := pointMul_linkedTracePublic mulS mulT (mulReference ps ds) (mulReference pt dt)
    ds.mulReturn dt.mulReturn same.mul.state.pc same.mul.state.stack same.mul.table same.mul.output
    same.mul.state.liveS same.mul.state.liveT same.mul.scalar
  obtain ⟨_, callEncodeS, callEncodeT⟩ := publicKey_encodeCall_linkedTracePublic ps pt
    same.multiplied.pc same.multiplied.stack same.multiplied.liveS same.multiplied.liveT
  have encoderOffset := (encodingOffsets windows base).1
  have encodeS := ps.encode
  have encodeT := pt.encode
  have mathS := ds.encoder
  have mathT := dt.encoder
  have publicEncoder := same.encoder
  rw [encoderOffset] at encodeS encodeT mathS mathT publicEncoder
  obtain ⟨_, runEncodeS, runEncodeT⟩ := encoder_linkedTracePublic encodeS encodeT mathS mathT publicEncoder
  rw [← encoderOffset] at runEncodeS runEncodeT
  obtain ⟨_, retS, retT⟩ := publicKey_return_linkedTracePublic ps pt
    same.encoded.pc same.encoded.stack same.encoded.liveS same.encoded.liveT
  have frontS := (callExpandS.append runExpandS).append (callMulS.append runMulS)
  have frontT := (callExpandT.append runExpandT).append (callMulT.append runMulT)
  exact ⟨_, (frontS.append (callEncodeS.append runEncodeS)).append retS,
    (frontT.append (callEncodeT.append runEncodeT)).append retT⟩

structure MatchedScheduledResult (windows : Bool) (base : Val) (auth : Authority)
    (s : Cpu) (env : Environment (publicKeyScope windows base s))
    (seed : Vector UInt8 32) (events : List Crypto.X86_64.Event) (out : Cpu) : Prop where
  schedule : LinkedSchedule windows base auth env 0 s events out
  reference : fieldAt out (s.regs.get .rsi) = Crypto.Ed25519.PublicKey.reference seed
  abi : PublicKeyABI s out
  platform : platformState out = platformState s
  shared : ∀ p, (publicKeyScope windows base s).shared p → out.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
private theorem scheduled {windows base auth s seed events}
    (path : PublicKeyPlacement windows base auth s) (data : PublicKeyReferencePlacement windows base auth s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (env : Environment (publicKeyScope windows base s))
    (trace : LinkedReplay windows base auth s events (publicKeyReturned windows base s)) :
    ∃ out, MatchedScheduledResult windows base auth s env seed events out := by
  obtain ⟨answer, abi⟩ := publicKeyReturned_reference path data
  obtain ⟨out, code, result, frame, machine, shared⟩ := liftResult trace answer abi geometry rights env
  exact ⟨out, code, result, frame, machine, shared⟩

set_option maxRecDepth 8192 in
theorem publicKey_scheduledMatchedResult {windows base a b s t seedS seedT}
    (ps : PublicKeyPlacement windows base a s) (pt : PublicKeyPlacement windows base b t)
    (ds : PublicKeyReferencePlacement windows base a s seedS)
    (dt : PublicKeyReferencePlacement windows base b t seedT)
    (gs : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (gt : CallerGeometry (x86Profile windows) base (t.regs.get .rsp) (t.regs.get .rdi) (t.regs.get .rsi))
    (rs : ScopedAuthority (publicKeyScope windows base s) a) (rt : ScopedAuthority (publicKeyScope windows base t) b)
    (envS : Environment (publicKeyScope windows base s)) (envT : Environment (publicKeyScope windows base t))
    (same : PublicKeyBoundaryMatch windows base s t) :
    ∃ events outS outT, MatchedScheduledResult windows base a s envS seedS events outS ∧
      MatchedScheduledResult windows base b t envT seedT events outT := by
  obtain ⟨events, traceS, traceT⟩ := publicKey_linkedTracePublic ps pt ds dt same
  obtain ⟨outS, left⟩ := scheduled ps ds gs rs envS traceS
  obtain ⟨outT, right⟩ := scheduled pt dt gt rt envT traceT
  exact ⟨events, outS, outT, left, right⟩

end Crypto.Ed25519.PublicKey.X86_64
