import Proofs.Ed25519Verify.X86DecodeAdmission
import Proofs.Ed25519Verify.ChildComposition

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event savedReg)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.Sign.X86_64 (Replay)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.Ed25519.PointDecode.X86_64 (Routine linkedArea LiteralContract Borrowed
  decoderResult decoderResult_reference expectedStatus inputBytes originalOrdinate storage callerOutput callerLink
  SavedLink textFootprint Finished SamePublic)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.PointEncode (Encoding)

theorem admitDecoder_scope {base root child scope auth}
    (call : DecoderDispatch base root child) (fr : FrameInput scope root auth)
    (text : DecoderText scope base child auth) (key : KeyInput scope root auth) :
    let c := admitDecoder call fr text key
    ScopedAuthority scope c.clipped ∧ ∀ p, textFootprint (decoderBase base) p → scope.protected p := by
  let c := admitDecoder call fr text key
  obtain ⟨workEq, linkEq, outEq, keyEq⟩ := call.regions
  have frameValid : (frame root).Valid := stackRegion_valid _ _ fr.space
  have insideWork : ∀ p, (storage child).Contains p → scope.exclusive p := fun p h =>
    fr.own p (regionSlice_inside (frame root) 520 648 frameValid (by change _ ≤ 1840; decide) p (workEq ▸ h))
  have insideOutput : ∀ p, (callerOutput child).Contains p → scope.exclusive p := fun p h =>
    fr.own p (regionSlice_inside (frame root) 1176 128 frameValid (by change _ ≤ 1840; decide) p (outEq ▸ h))
  have insideLink : ∀ p, (callerLink child).Contains p → scope.exclusive p := fun p h =>
    fr.own p (regionSlice_inside (frame root) 1168 8 frameValid (by change _ ≤ 1840; decide) p (linkEq ▸ h))
  have held (p) : (Borrowed (decoderBase base) child).protected p → scope.protected p := by
    intro hp
    rcases hp with hp | hp
    · rcases hp with code | input | link
      · exact .inl (text.hold p code)
      · exact .inl (key.hold p (keyEq ▸ input))
      · exact .inr (insideLink p link)
    · exact hp.elim (fun work => .inr (insideWork p work)) (fun out => .inr (insideOutput p out))
  refine ⟨⟨fun p h => held p (c.permissions.read p h), ?_,
    fun p h => held p (c.permissions.exec p h)⟩, ?_⟩
  · intro p h
    exact (c.permissions.write p h).elim (insideWork p) (insideOutput p)
  · rintro p ⟨r, h⟩
    exact .inl (text.hold p (r.inside text.valid p h))

theorem DecoderText.transfer {scope base initial now auth events}
    (text : DecoderText scope base initial auth) (fr : FrameInput scope initial auth)
    (path : Replay scope initial events now) :
    DecoderText scope base now auth := by
  refine {text with image := ?_}
  intro r j within
  have addr := caller_region_contains_offset _ (r.valid text.valid) j within
  have shared := text.hold _ (r.inside text.valid _ addr)
  exact (congrArg UInt8.ofBitVec (path.frame _ (fr.separate _ shared))).trans (text.image r j within)

abbrev ArgPoint := Encoding × Encoding × Encoding × Encoding

structure DecodeResult (base : Val) (root child out : Cpu) : Prop where
  pc : out.rip = base + 41#64
  live : out.ms = none
  stack : out.regs.get .rsp = root.regs.get .rsp - 664#64
  abi : ∀ i : Fin 6, out.regs.get (savedReg i) = child.regs.get (savedReg i)
  status : out.regs.get .rax = if (decodeCalls (inputBytes child)).isSome then 0#64 else 5#64
  value : ∀ (point : ArgPoint), decodeCalls (inputBytes child) = some point →
    fieldAt out (root.regs.get .rsp - 664#64) = point.1 ∧
    fieldAt out (root.regs.get .rsp - 664#64 + 32#64) = point.2.1 ∧
    fieldAt out (root.regs.get .rsp - 664#64 + 64#64) = point.2.2.1 ∧
    fieldAt out (root.regs.get .rsp - 664#64 + 96#64) = point.2.2.2
  frame : ∀ p, ¬(regionSlice (frame root) 520 648).Contains p →
    ((decodeCalls (inputBytes child)).isNone ∨ ¬(regionSlice (frame root) 1176 128).Contains p) →
    out.mem.read p = child.mem.read p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem decode_native_result {base root child scope auth out events}
    (call : DecoderDispatch base root child) (fr : FrameInput scope root auth)
    (text : DecoderText scope base child auth) (key : KeyInput scope root auth)
    (run : Finished (admitDecoder call fr text key) child out events (decoderResult child)) :
    Replay scope child events out ∧ DecodeResult base root child out := by
  let c := admitDecoder call fr text key
  obtain ⟨rights, held⟩ := admitDecoder_scope call fr text key
  have result := decoderResult_reference child
  refine ⟨decoder_replay run.path rights text.valid held,
    ⟨run.pc.trans call.link, run.live, ?_, run.saved, ?_, ?_, ?_⟩⟩
  · rw [run.stack, show c.cpu.regs.get .rsp = _ from call.stack]
    bv_omega
  · rw [run.status, ← result]
    change expectedStatus (decoderResult child) = _
    cases h : decoderResult child <;> rfl
  · intro point h
    rw [← result] at h
    cases d : decoderResult child with
    | none => rw [d] at h; cases h
    | some x =>
      rw [d] at h
      have eq := Option.some.inj h
      obtain ⟨xx, yy, zz, tt⟩ := run.output x d
      rw [show c.cpu.regs.get .rsi = _ from call.output] at xx yy zz tt
      exact ⟨xx.trans (congrArg Prod.fst eq), yy.trans (congrArg (fun a => a.2.1) eq),
        zz.trans (congrArg (fun a => a.2.2.1) eq), tt.trans (congrArg (fun a => a.2.2.2) eq)⟩
  · intro p work keep
    apply run.frame p (call.regions.1 ▸ work)
    rw [← result] at keep
    rcases keep with bad | away
    · left
      change (decoderResult child).isNone = true
      cases h : decoderResult child with
      | none => rfl
      | some _ => rw [h] at bad; cases bad
    · exact .inr (call.regions.2.2.1 ▸ away)

theorem decode_serial {base root child scope auth}
    (call : DecoderDispatch base root child) (fr : FrameInput scope root auth)
    (text : DecoderText scope base child auth) (key : KeyInput scope root auth)
    (literal : LiteralContract (admitDecoder call fr text key)) :
    ∃ out events, Replay scope child events out ∧
      events.length ≤ Crypto.Ed25519.PointDecode.X86_64.instructionBound ∧ DecodeResult base root child out := by
  obtain ⟨out, events, run, bound, _⟩ := (admitDecoder call fr text key).nativeDecode literal
  have result := decode_native_result call fr text key run
  exact ⟨out, events, result.1, bound, result.2⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem decode_pair {base root other u v scope left right}
    (ca : DecoderDispatch base root u) (cb : DecoderDispatch base other v)
    (frameA : FrameInput scope root left) (frameB : FrameInput scope other right)
    (textA : DecoderText scope base u left) (textB : DecoderText scope base v right)
    (keyA : KeyInput scope root left) (keyB : KeyInput scope other right)
    (literalA : LiteralContract (admitDecoder ca frameA textA keyA))
    (literalB : LiteralContract (admitDecoder cb frameB textB keyB))
    (sp : root.regs.get .rsp = other.regs.get .rsp)
    (key : root.regs.get .rdi = other.regs.get .rdi)
    (encoding : inputBytes u = inputBytes v) :
    ∃ outA outB events, Replay scope u events outA ∧ Replay scope v events outB ∧
      events.length ≤ Crypto.Ed25519.PointDecode.X86_64.instructionBound ∧
      DecodeResult base root u outA ∧ DecodeResult base other v outB := by
  let left := admitDecoder ca frameA textA keyA
  let right := admitDecoder cb frameB textB keyB
  have common : SamePublic left right := ⟨ca.stack.trans (sp ▸ cb.stack.symm),
    ca.key.trans (key ▸ cb.key.symm), ca.output.trans (sp ▸ cb.output.symm), encoding,
    ca.link.trans cb.link.symm⟩
  obtain ⟨outA, events, runA, cost, publicA⟩ := left.nativeDecode literalA
  obtain ⟨outB, _, runB, _, publicB⟩ := right.nativeDecode literalB
  have trace := publicA.paired publicB common
  have one := decode_native_result ca frameA textA keyA runA
  have two := decode_native_result cb frameB textB keyB runB
  exact ⟨outA, outB, events, one.1, trace.symm ▸ two.1, cost, one.2, two.2⟩

#print axioms decode_pair

end Crypto.Ed25519.Verify.X86_64
