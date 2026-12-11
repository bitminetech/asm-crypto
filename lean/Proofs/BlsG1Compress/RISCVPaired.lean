import Proofs.BlsG1Compress.RISCVSerialTail

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.AES128CTR.RISCV64 (observations observations_length)

local notation "AffineRun" => Crypto.BlsG1Affine.RISCV64.Native
local notation "BytesEvents" => Crypto.BlsFpToBytes.RISCV64.StandardCall.events
local notation "SignEvents" => Crypto.BlsFpSignBit.RISCV64.StandardCall.events

structure Events where
  head : List (List Access)
  affine : List (List Access)
  callBytes : List (List Access)
  bytes : List (List Access)
  callSign : List (List Access)
  sign : List (List Access)
  tail : List (List Access)

def Events.all (e : Events) := e.head ++ e.affine ++ e.callBytes ++ e.bytes ++ e.callSign ++ e.sign ++ e.tail

def frontEvents (s : CPU) := headEvents s ++ observations Callee.affine.segment (headEnd s)

def instructionBound : Nat := capture.length + scanStart.length + (scanCode 6).length + mark.length +
  Callee.affine.segment.length + Crypto.BlsG1Affine.RISCV64.instructionBound + Callee.toBytes.segment.length +
  Crypto.BlsFpToBytes.RISCV64.StandardCall.stepBound + Callee.signBit.segment.length + Crypto.BlsFpSignBit.RISCV64.StandardCall.stepBound +
  emit.length + finish.length

structure SerialPath {base : Addr} (c : Invocation base) (e : Events) (aff bytes sign : CPU) : Prop where
  head : Replay riscvInstructions base c.cpu e.head (affineEntry c.cpu)
  affine : AffineRun (affineInvocation c) (affineEntry c.cpu) e.affine aff
  affineFacts : AfterAffine base c.cpu aff
  affineContext : Context c aff
  bytesCall : Replay riscvInstructions base aff e.callBytes (bytesEntry aff)
  bytesPath : ∃ a b d f g p q r s, e.bytes = BytesEvents a b d f g ∧
    BytesNative (bytesChild affineFacts affineContext) (bytesEntry aff) a b d f g p q r s bytes
  bytesFacts : AfterBytes base c.cpu aff bytes
  bytesContext : Context c bytes
  signCall : Replay riscvInstructions base bytes e.callSign (signEntry bytes)
  signPath : ∃ a b d f g p q r s, e.sign = SignEvents a b d f g ∧
    SignNative (signChild affineFacts bytesFacts bytesContext) (signEntry bytes) a b d f g p q r s sign
  signFacts : AfterSign base c.cpu bytes sign
  signContext : Context c sign
  tail : Replay riscvInstructions base sign e.tail (returned (emitted sign))
  result : Result c (returned (emitted sign))
  bound : e.all.length ≤ instructionBound

theorem bytesChild_project {base : Addr} {c : Invocation base} {s : CPU}
    (aff : AfterAffine base c.cpu s) (ctx : Context c s) : (bytesChild aff ctx).cpu =
    Crypto.BlsFp6Mul.RISCV64.view (Crypto.BlsFpToBytes.RISCV64.StandardCall.scope (Callee.toBytes.base base) (bytesEntry s)) (bytesEntry s) :=
  toBytesInvocation_cpu _ _

private theorem complete_bound {base : Addr} {c : Invocation base} {aff bytes sign : CPU} {affEvent : List (List Access)}
    {aa₀ aa₁ aa₂ aa₃ aa₄ bb₀ bb₁ bb₂ bb₃ bb₄ : List (List Access)} {p q r s t u v w : CPU}
    {a : AfterAffine base c.cpu aff} {ca : Context c aff} {b : AfterBytes base c.cpu aff bytes} {cb : Context c bytes}
    (fa : affEvent.length ≤ Crypto.BlsG1Affine.RISCV64.instructionBound)
    (fb : BytesNative (bytesChild a ca) (bytesEntry aff) aa₀ aa₁ aa₂ aa₃ aa₄ p q r s bytes)
    (fs : SignNative (signChild a b cb) (signEntry bytes) bb₀ bb₁ bb₂ bb₃ bb₄ t u v w sign) :
    (Events.all ⟨frontEvents c.cpu, affEvent, observations Callee.toBytes.segment aff,
      BytesEvents aa₀ aa₁ aa₂ aa₃ aa₄, observations Callee.signBit.segment bytes,
      SignEvents bb₀ bb₁ bb₂ bb₃ bb₄, tailEvents sign⟩).length ≤ instructionBound := by
  have bytesCount : (BytesEvents aa₀ aa₁ aa₂ aa₃ aa₄).length = Crypto.BlsFpToBytes.RISCV64.StandardCall.stepBound := by
    simp only [Crypto.BlsFpToBytes.RISCV64.StandardCall.events, List.length_append, fb.start.event_count, fb.before.event_count,
      fb.product.event_count, fb.after.event_count, fb.finish.event_count, Crypto.BlsFpToBytes.RISCV64.StandardCall.stepBound,
      Crypto.BlsFpCanonical.RISCV64.StandardCall.stepBound, Nat.add_assoc]
  have signCount : (SignEvents bb₀ bb₁ bb₂ bb₃ bb₄).length = Crypto.BlsFpSignBit.RISCV64.StandardCall.stepBound := by
    simp only [Crypto.BlsFpSignBit.RISCV64.StandardCall.events, List.length_append, fs.start.event_count, fs.before.event_count,
      fs.product.event_count, fs.after.event_count, fs.finish.event_count, Crypto.BlsFpSignBit.RISCV64.StandardCall.stepBound,
      Crypto.BlsFpCanonical.RISCV64.StandardCall.stepBound, Nat.add_assoc]
  simp only [Events.all, List.length_append, bytesCount, signCount, frontEvents, headEvents, tailEvents,
    observations_length, instructionBound]
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
private theorem serial_complete {base : Addr} (c : Invocation base) {aff : CPU} {events : List (List Access)}
    (run : AffineRun (affineInvocation c) (affineEntry c.cpu) events aff) (fa : AfterAffine base c.cpu aff)
    (ca : Context c aff) (bound : events.length ≤ Crypto.BlsG1Affine.RISCV64.instructionBound) :
    ∃ eb bytes es sign, SerialPath c ⟨frontEvents c.cpu, events, observations Callee.toBytes.segment aff,
      eb, observations Callee.signBit.segment bytes, es, tailEvents sign⟩ aff bytes sign := by
  have start := head_replay c
  have first := replay_append start (call_replay .affine (head_cursor c) ((context_initial c).advance start))
  have callBytes := call_replay .toBytes fa.cursor ca
  obtain ⟨a, b, d, e, f, p, q, r, s, out, ran⟩ := bytes_native (bytesChild fa ca) (bytesChild_project fa ca)
  have facts := bytes_result c fa ca ran
  have mid := ran.context (bytes_call_context fa ca)
  have callSign := call_replay .signBit facts.cursor mid
  obtain ⟨a', b', d', e', f', p', q', r', s', out', ran'⟩ :=
    sign_native (signChild fa facts mid) (signChild_project fa facts mid)
  have facts' := sign_result c fa facts mid ran'
  have final := ran'.context (sign_call_context facts mid)
  obtain ⟨tail, result⟩ := serial_tail c fa facts facts' final
  exact ⟨BytesEvents a b d e f, out, SignEvents a' b' d' e' f', out',
    ⟨first, run, fa, ca, callBytes, ⟨a, b, d, e, f, p, q, r, s, rfl, ran⟩, facts, mid,
      callSign, ⟨a', b', d', e', f', p', q', r', s', rfl, ran'⟩, facts', final, tail, result,
      complete_bound bound ran ran'⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem complete_pair {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ (e f : Events) (ap aq ar bp bq br : CPU), e.all = f.all ∧ SerialPath a e ap aq ar ∧ SerialPath b f bp bq br := by
  obtain ⟨ap, bp, events, bound, pa, pb, fa, fb, ca, cb⟩ := affine_pair a b same
  obtain ⟨ea, aq, sa, ar, left⟩ := serial_complete a pa fa ca bound
  obtain ⟨eb, bq, sb, br, right⟩ := serial_complete b pb fb cb bound
  obtain ⟨a₀, a₁, a₂, a₃, a₄, _, _, _, _, eaEq, bytesA⟩ := left.bytesPath
  obtain ⟨b₀, b₁, b₂, b₃, b₄, _, _, _, _, ebEq, bytesB⟩ := right.bytesPath
  have bytesEq : ea = eb := eaEq.trans ((Crypto.BlsFpToBytes.RISCV64.StandardCall.public_trace
    (bytes_public same left.affineFacts right.affineFacts left.affineContext right.affineContext)
    bytesA.original bytesB.original).trans ebEq.symm)
  obtain ⟨a₀, a₁, a₂, a₃, a₄, _, _, _, _, saEq, signA⟩ := left.signPath
  obtain ⟨b₀, b₁, b₂, b₃, b₄, _, _, _, _, sbEq, signB⟩ := right.signPath
  have signEq : sa = sb := saEq.trans ((Crypto.BlsFpSignBit.RISCV64.StandardCall.public_trace
    (sign_public same left.affineFacts right.affineFacts left.bytesFacts right.bytesFacts left.bytesContext right.bytesContext)
    signA.original signB.original).trans sbEq.symm)
  refine ⟨_, _, ap, aq, ar, bp, bq, br, ?_, left, right⟩
  simp only [Events.all, frontEvents, head_public a b same,
    call_public .affine ((head_cursor a).pc.trans (head_cursor b).pc.symm),
    call_public .toBytes (fa.cursor.pc.trans fb.cursor.pc.symm), bytesEq,
    call_public .signBit (left.bytesFacts.cursor.pc.trans right.bytesFacts.cursor.pc.symm), signEq,
    tail_public same left.signFacts right.signFacts]

end Crypto.BlsG1Compress.RISCV64
