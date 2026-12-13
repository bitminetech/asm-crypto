import Proofs.Ed25519Verify.X86Caller

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.X86_64 (Event savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointDecode.X86_64 (Routine Caller Slot linkedArea LiteralContract inputBytes literalValue slotValue)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.Ed25519.PointAdd.X86_64 (memoryWordsAgrees)
open Crypto.X25519.Add (fieldRegion Words)
open Native (Replay)

structure OuterRegisters (root cursor : Cpu) : Prop where
  stack : cursor.regs.get .rsp = root.regs.get .rsp - 664#64
  key : cursor.regs.get .rbx = root.regs.get .rdi
  descriptor : cursor.regs.get .rbp = root.regs.get .rsi
  signature : cursor.regs.get .r12 = root.regs.get .rdx
  flag : cursor.regs.get .r13 = root.regs.get .rcx

theorem OuterRegisters.preserve {root before after : Cpu} (r : OuterRegisters root before)
    (sp : after.regs.get .rsp = before.regs.get .rsp)
    (saved : ∀ i : Fin 6, after.regs.get (savedReg i) = before.regs.get (savedReg i)) :
    OuterRegisters root after :=
  ⟨sp.trans r.stack, (saved 0).trans r.key, (saved 1).trans r.descriptor,
    (saved 2).trans r.signature, (saved 3).trans r.flag⟩

def decoderChild (root : Cpu) : Cpu := decodeEntry (entered root)

set_option maxRecDepth 10000 in
theorem EntryInput.decoderTarget {profile base scope root} (c : EntryInput profile base scope root) :
    canonical (decoderBase base) = true := by
  apply c.frameInput.canonical
  have p := caller_region_contains_offset (linkedArea (decoderBase base)) c.decoder.valid 0 (by change 0 < 2352; decide)
  change (linkedArea (decoderBase base)).Contains (decoderBase base + 0#64) at p
  rw [BitVec.add_zero] at p
  exact .inl (c.decoder.hold _ p)

theorem EntryInput.decoderDispatch {profile base scope root} (c : EntryInput profile base scope root) :
    DecoderDispatch base root (decoderChild root) :=
  decoder_dispatch_from_entry base root c.pc c.live c.decoderTarget
    (c.frameInput.canonical _ (c.ownsText 41 (by decide +kernel)))

set_option maxRecDepth 12000 in
theorem EntryInput.prefix {profile base scope root} (c : EntryInput profile base scope root) :
    ∃ events, Replay scope root events (decoderChild root) ∧
      events = Crypto.SHA512Block.X86_64.blockObservation save root ++ decoderTrace base (root.regs.get .rsp - 664#64) ∧
      events.length = 14 := by
  obtain ⟨head, ran, count, trace⟩ := c.localEntry
  have info := entered_shape root
  have pc : (entered root).rip = base + 17#64 := info.2.1.trans (by rw [c.pc])
  have stk : (entered root).regs.get .rsp = root.regs.get .rsp - 664#64 := by rw [info.2.2.1, Regs.get_set_same]
  have edge := decoder_call_replay pc (info.1.trans c.live) (c.rootBytes ran) c.textAuthority c.localScoped c.ownsText
    (fun j fit => by
      rw [stk, BitVec.sub_sub]
      exact c.frameInput.own _ (c.frameOffset 1168 8 j (by decide) fit)) c.decoderTarget
  rw [stk] at edge
  refine ⟨_, ran.append (Replay.ofSign edge), by rw [trace], ?_⟩
  rw [List.length_append, count]
  rfl

theorem EntryInput.decoderResources {profile base scope root t events}
    (c : EntryInput profile base scope root) (path : Replay scope root events t) :
    DecoderText scope base t c.physical := by
  refine {c.decoder with image := ?_}
  intro r j fit
  have there := caller_region_contains_offset _ (r.valid c.decoder.valid) j fit
  exact (congrArg UInt8.ofBitVec (path.frame _
    (c.frameInput.separate _ (c.decoder.hold _ (r.inside c.decoder.valid _ there))))).trans (c.decoder.image r j fit)

theorem EntryInput.decoderLiterals {profile base scope root events}
    (c : EntryInput profile base scope root) (path : Replay scope root events (decoderChild root)) :
    LiteralContract (admitDecoder c.decoderDispatch c.frameInput (c.decoderResources path) c.key) := by
  let call := admitDecoder c.decoderDispatch c.frameInput (c.decoderResources path) c.key
  intro off valid
  let a := Slot.literal off
  have address : (a.area call).base = decoderBase base + BitVec.ofNat 64 off := rfl
  have eq := memoryWordsAgrees (decoderChild root) root (a.area call).base
    ((a.field call).symm ▸ a.extent call valid) (fun p h =>
      path.frame p (c.frameInput.separate p (c.decoder.hold p
        (a.contains call valid (a.field call ▸ h)))))
  change fieldAt (decoderChild root) (a.area call).base = literalValue off
  exact (congrArg Words.bytes eq).trans (address.symm ▸ c.decoderLiteral off valid)

theorem EntryInput.keyBytes {profile base scope root t events}
    (c : EntryInput profile base scope root) (path : Replay scope root events t)
    (key : t.regs.get .rdi = root.regs.get .rdi) :
    inputBytes t = inputBytes root := by
  unfold inputBytes
  rw [key]
  exact congrArg Words.bytes (memoryWordsAgrees t root (root.regs.get .rdi) c.key.valid
    (fun p h => path.frame p (c.frameInput.separate p (c.key.hold p h))))

set_option maxRecDepth 12000 in
theorem EntryInput.decodedRegisters {profile base scope root out}
    (c : EntryInput profile base scope root)
    (done : DecodeResult base root (decoderChild root) out) :
    OuterRegisters root out := by
  have model := decoder_enter base (entered root) ((entered_shape root).1.trans c.live)
    ((entered_shape root).2.1.trans (by rw [c.pc])) c.decoderTarget
  have shape := decoder_setup (entered root) ((entered_shape root).1.trans c.live)
  refine ⟨done.stack, ?_, ?_, ?_, ?_⟩
  · change out.regs.get (savedReg 0) = root.regs.get .rdi
    rw [done.abi 0, show savedReg 0 = .rbx from rfl, decoderChild, model, shape, (entered_shape root).2.2.1]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · change out.regs.get (savedReg 1) = root.regs.get .rsi
    rw [done.abi 1, show savedReg 1 = .rbp from rfl, decoderChild, model, shape, (entered_shape root).2.2.1]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · change out.regs.get (savedReg 2) = root.regs.get .rdx
    rw [done.abi 2, show savedReg 2 = .r12 from rfl, decoderChild, model, shape, (entered_shape root).2.2.1]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · change out.regs.get (savedReg 3) = root.regs.get .rcx
    rw [done.abi 3, show savedReg 3 = .r13 from rfl, decoderChild, model, shape, (entered_shape root).2.2.1]
    simp (config := {decide := true}) [Regs.get_set_ne]

set_option maxRecDepth 12000 in
theorem EntryInput.decode_pair_from_root {profile base scope s t}
    (a : EntryInput profile base scope s) (b : EntryInput profile base scope t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (key : s.regs.get .rdi = t.regs.get .rdi)
    (encoding : inputBytes s = inputBytes t) :
    ∃ outA outB events, Replay scope s events outA ∧ Replay scope t events outB ∧
      events.length ≤ 14 + Crypto.Ed25519.PointDecode.X86_64.instructionBound ∧
      DecodeResult base s (decoderChild s) outA ∧ DecodeResult base t (decoderChild t) outB := by
  obtain ⟨first, p, pa, count⟩ := a.prefix
  obtain ⟨second, q, qa, _⟩ := b.prefix
  have commonPrefix : first = second := by
    rw [pa, qa, sp]
    congr 1
    exact Crypto.Ed25519.PublicKey.X86_64.callerEnter_tracePublic 616#64 7
      (a.pc.trans b.pc.symm) sp a.live b.live
  have sameInput := (a.keyBytes p a.decoderDispatch.key).trans
    (encoding.trans (b.keyBytes q b.decoderDispatch.key).symm)
  obtain ⟨outA, outB, events, runA, runB, cost, resA, resB⟩ := decode_pair
    a.decoderDispatch b.decoderDispatch a.frameInput b.frameInput
    (a.decoderResources p) (b.decoderResources q) a.key b.key (a.decoderLiterals p) (b.decoderLiterals q)
    sp key sameInput
  refine ⟨outA, outB, first ++ events, p.append (Replay.ofSign runA),
    (commonPrefix.symm ▸ q).append (Replay.ofSign runB), ?_, resA, resB⟩
  rw [List.length_append, count]
  omega

#print axioms EntryInput.decode_pair_from_root

end Crypto.Ed25519.Verify.X86_64
