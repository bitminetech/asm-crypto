import Proofs.Poly1305.ARM64AeadSerial
import Proofs.Poly1305.ARM64AeadTraceEffects
import Proofs.ChaCha20.ARM64BlockTrace
import Proofs.ChaCha20.ARM64XorWrapperTrace

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice)
open Crypto.ChaCha20.ARM64 (block_public_trace xor_whole_public_trace xorBufferState)

structure AeadPublic {base mode} (a b : AeadInvocation base mode) (release : Bool) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  key : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  nonce : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
  text : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2
  aad : a.cpu.readReg64 .x3 = b.cpu.readReg64 .x3
  output : a.cpu.readReg64 .x4 = b.cpu.readReg64 .x4
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr
  textOffset : a.text.offset = b.text.offset
  aadOffset : a.aad.offset = b.aad.offset
  textSize : a.text.bytes.size = b.text.bytes.size
  aadSize : a.aad.bytes.size = b.aad.bytes.size
  capacity : a.capacity = b.capacity
  authentication : release = true → mode = .openPacket → gatesRead mode a.text.bytes.size a.capacity = none →
    (acceptsTag a ↔ acceptsTag b)

abbrev SameAeadPublic {base mode} (a b : AeadInvocation base mode) := AeadPublic a b true

abbrev SameAeadLayout {base mode} (a b : AeadInvocation base mode) := AeadPublic a b false

theorem AeadPublic.workspace {base mode a b release} (h : @AeadPublic base mode a b release) :
    aeadWorkspace a.cpu = aeadWorkspace b.cpu := congrArg (· - 256#64) h.stack

theorem AeadPublic.cipherLength {base mode a b release} (h : @AeadPublic base mode a b release) :
    cipherLength a = cipherLength b := by
  cases mode
  · exact h.textSize
  · exact congrArg (· - 16) h.textSize

theorem AeadPublic.cipherAddress {base mode a b release} (h : @AeadPublic base mode a b release) :
    ciphertextAddr a.cpu a.text mode = ciphertextAddr b.cpu b.text mode := by
  cases mode <;> simp only [ciphertextAddr, aeadOutputPayload, aeadInputPayload, regionSlice, aeadTextRegion,
    aeadOutputRegion, h.text, h.output, h.textOffset]

theorem AeadPublic.gates {base mode a b release} (h : @AeadPublic base mode a b release) :
    gatesRead mode a.text.bytes.size a.capacity = gatesRead mode b.text.bytes.size b.capacity := by
  rw [h.textSize, h.capacity]

theorem AeadPublic.gateEvents {base mode a b release} (h : @AeadPublic base mode a b release) :
    aeadGateEvents a = aeadGateEvents b := by
  have pc := a.pc.trans b.pc.symm
  cases mode <;> simp only [aeadGateEvents, pc, h.stack, h.workspace, h.text, h.output, h.textSize, h.capacity]

theorem AeadPublic.leaveEvents {base mode a b release} (h : @AeadPublic base mode a b release) :
    aeadLeaveEvents a = aeadLeaveEvents b := by simp only [aeadLeaveEvents, h.workspace, h.stack, h.link]

theorem AeadKeyTrace.public {base mode a b x y release} (h : @AeadPublic base mode a b release)
    (left : AeadKeyTrace a x) (right : AeadKeyTrace b y) : x = y := by
  obtain ⟨s, one, initS, seqS, headS, entryS, codeS, pcS, spS, keyS, counterS, nonceS, dstS, linkS, runS, helperS⟩ := left.trace
  obtain ⟨t, two, initT, seqT, headT, entryT, _, pcT, spT, keyT, counterT, nonceT, dstT, linkT, runT, helperT⟩ := right.trace
  have body := block_public_trace s t entryS entryT ⟨spS.trans (h.workspace.trans spT.symm),
    keyS.trans (h.key.trans keyT.symm),
    counterS.trans ((congrArg (· + 128#64) h.workspace).trans counterT.symm), nonceS.trans (h.nonce.trans nonceT.symm),
    dstS.trans (h.workspace.trans dstT.symm), linkS.trans linkT.symm⟩ pcS pcT codeS runS runT
  have call : one = two := headS.trans ((congrArg₂ List.cons (by rw [h.workspace]) body).trans headT.symm)
  have helper : initS = initT := by
    simp only [aeadStatePtr, h.workspace] at helperS
    exact helperS.determined helperT
  rw [seqS, seqT, h.workspace, call, helper]

theorem AeadXorTrace.public {base mode a b id x y release} (h : @AeadPublic base mode a b release)
    (left : AeadXorTrace a id x) (right : AeadXorTrace b id y) : x = y := by
  obtain ⟨s, headS, pcS, linkS, rawS, entryS, codeS, runS⟩ := left.trace
  obtain ⟨t, headT, pcT, linkT, rawT, entryT, codeT, runT⟩ := right.trace
  have argS := rawS.normalized
  have argT := rawT.normalized
  have stack := rawS.sp.trans (h.workspace.trans rawT.sp.symm)
  have pc := pcS.trans pcT.symm
  have counter := rawS.counter.trans ((congrArg (· + 128#64) stack).trans rawT.counter.symm)
  have count := rawS.count.trans ((congrArg (· + 136#64) stack).trans rawT.count.symm)
  have src : (aeadInputPayload a.cpu a.text (mode.ciphertextSize a.text.bytes)).base =
      (aeadInputPayload b.cpu b.text (mode.ciphertextSize b.text.bytes)).base := by
    simp only [aeadInputPayload, aeadTextRegion, regionSlice, h.text, h.textOffset]
  have dst : (aeadOutputPayload a.cpu 0 (mode.ciphertextSize a.text.bytes)).base =
      (aeadOutputPayload b.cpu 0 (mode.ciphertextSize b.text.bytes)).base := by
    simp only [aeadOutputPayload, aeadOutputRegion, regionSlice, h.output]
  have tails := xor_whole_public_trace
    ⟨pc, counter, count, ⟨congrArg (· + 16#64) pc, argS.sp.trans (h.workspace.trans argT.sp.symm),
      argS.key.trans (h.key.trans argT.key.symm), argS.nonce.trans (h.nonce.trans argT.nonce.symm),
      argS.input.trans (src.trans argT.input.symm), argS.output.trans (dst.trans argT.output.symm),
      BitVec.eq_of_toNat_eq (argS.count.trans (h.cipherLength.trans argT.count.symm)), linkS.trans linkT.symm⟩⟩
    pcS codeS codeT entryS entryT runS runT
  exact headS.trans ((congrArg₂ List.cons (by rw [h.workspace]) tails).trans headT.symm)

theorem CiphertextSetupTrace.public {base mode a b x y release} (h : @AeadPublic base mode a b release)
    (one : CiphertextSetupTrace a x) (two : CiphertextSetupTrace b y) : x = y := by
  have common : ciphertextSetupEvents a = ciphertextSetupEvents b := by
    cases mode <;> simp only [ciphertextSetupEvents, h.workspace, h.text]
  cases mode
  · obtain ⟨left, e, replayS⟩ := one
    obtain ⟨right, f, replayT⟩ := two
    rw [e, f, common, replayS.public h replayT]
  · exact one.trans (common.trans two.symm)

theorem AeadAadTrace.public {base mode a b x y release} (h : @AeadPublic base mode a b release)
    (left : AeadAadTrace a x) (right : AeadAadTrace b y) : x = y := by
  obtain ⟨one, e, left⟩ := left.trace
  obtain ⟨two, f, right⟩ := right.trace
  have tail : one = two := by
    simp only [aeadStatePtr, h.workspace, h.aad, h.aadOffset, h.aadSize] at left
    exact left.determined right
  rw [e, f, h.workspace, h.aad, tail]

theorem AeadDataTrace.public {base mode a b x y release} (h : @AeadPublic base mode a b release)
    (left : AeadDataTrace a x) (right : AeadDataTrace b y) : x = y := by
  obtain ⟨one, e, left⟩ := left.trace
  obtain ⟨two, f, right⟩ := right.trace
  have tail : one = two := by
    simp only [aeadStatePtr, h.workspace, h.cipherAddress, h.cipherLength] at left
    exact left.determined right
  rw [e, f, h.workspace, tail]

theorem AeadLengthsTrace.public {base mode a b x y release} (h : @AeadPublic base mode a b release)
    (left : AeadLengthsTrace a x) (right : AeadLengthsTrace b y) : x = y := by
  obtain ⟨s, one, e, pcS, spS, addrS, readS, loS, hiS, clS, chS, left⟩ := left.trace
  obtain ⟨t, two, f, pcT, spT, addrT, readT, loT, hiT, clT, chT, right⟩ := right.trace
  have tail : one = two := by
    simp only [aeadStatePtr, lengthBlockAddr, h.workspace] at left
    exact left.determined right
  rw [e, f, lengths_arg_events s readS loS hiS clS chS, lengths_arg_events t readT loT hiT clT chT,
    pcS, pcT, spS, spT, addrS, addrT, h.workspace, h.aad, tail]

theorem AeadEmitTrace.public {base mode a b x y release} (h : @AeadPublic base mode a b release)
    (left : AeadEmitTrace a x) (right : AeadEmitTrace b y) : x = y := by
  obtain ⟨one, e, left⟩ := left.trace
  obtain ⟨two, f, right⟩ := right.trace
  have tail : one = two := by
    simp only [aeadStatePtr, aeadTagAddr, h.workspace] at left
    exact left.determined right
  rw [e, f, h.workspace, tail]

theorem SealOutputTrace.public {base a b x y release} (h : @AeadPublic base .seal a b release)
    (left : SealOutputTrace a x) (right : SealOutputTrace b y) : x = y := by
  obtain ⟨s, e, pcS, spS, oS, targetS, loS, hiS, wloS, whiS, os, cs⟩ := left.trace
  obtain ⟨t, f, pcT, spT, oT, targetT, loT, hiT, wloT, whiT, ot, ct⟩ := right.trace
  rw [e, f, seal_output_events s loS hiS wloS whiS os cs, seal_output_events t loT hiT wloT whiT ot ct,
    pcS, pcT, spS, spT, oS, oT, targetS, targetT, h.workspace, h.output, h.textSize]

theorem VerifyTagTrace.public {base a b x y release} (h : @AeadPublic base .openPacket a b release)
    (auth : acceptsTag a ↔ acceptsTag b)
    (left : VerifyTagTrace a x (decide (acceptsTag a))) (right : VerifyTagTrace b y (decide (acceptsTag b))) : x = y := by
  obtain ⟨s, e, pcS, spS, tagS, rS, wS, loS, hiS, nextS⟩ := left.trace
  obtain ⟨t, f, pcT, spT, tagT, rT, wT, loT, hiT, nextT⟩ := right.trace
  rw [e, f, verify_tag_events s rS wS loS hiS, verify_tag_events t rT wT loT hiT,
    pcS, pcT, spS, spT, tagS, tagT, h.workspace, h.text, h.textOffset, h.cipherLength, nextS, nextT]
  have agreed : decide (acceptsTag a) = decide (acceptsTag b) := by
    by_cases pass : acceptsTag a
    · simp only [decide_eq_true pass, decide_eq_true (auth.mp pass)]
    · have fail : ¬ acceptsTag b := fun yes => pass (auth.mpr yes)
      simp only [decide_eq_false pass, decide_eq_false fail]
  rw [agreed]

theorem VerifyTagTrace.beforeBranch {base} {a b : AeadInvocation base .openPacket} {x y}
    (h : SameAeadLayout a b)
    (left : VerifyTagTrace a x (decide (acceptsTag a)))
    (right : VerifyTagTrace b y (decide (acceptsTag b))) :
    x.dropLast = y.dropLast := by
  obtain ⟨s, e, pcS, spS, tagS, rS, wS, loS, hiS, _⟩ := left.trace
  obtain ⟨t, f, pcT, spT, tagT, rT, wT, loT, hiT, _⟩ := right.trace
  rw [e, f, verify_tag_events s rS wS loS hiS, verify_tag_events t rT wT loT hiT]
  simp only [List.dropLast_append_of_ne_nil (by simp : [_] ≠ []), List.dropLast_singleton, List.append_nil]
  rw [pcS, pcT, spS, spT, tagS, tagT, h.workspace, h.text, h.textOffset, h.cipherLength]

theorem VerifyTagTrace.disclosureEvent {base} {c : AeadInvocation base .openPacket} {events outcome}
    (trace : VerifyTagTrace c events outcome) :
    events.getLast? = some (branchEvent (LinkedRoutine.openPacket.address base + 0x128#64)
      (aeadWorkspace c.cpu) (LinkedRoutine.openPacket.address base + (if outcome then 0x12c#64 else 0x164#64))) := by
  obtain ⟨s, eq, pc, sp, _, r, w, lo, hi, next⟩ := trace.trace
  rw [eq, verify_tag_events s r w lo hi, pc, sp, next, BitVec.add_assoc]
  simp

theorem AeadTailTrace.openComparison {base} {c : AeadInvocation base .openPacket} {events}
    (h : AeadTailTrace c events) :
    ∃ compared rest, events = compared ++ rest ∧ VerifyTagTrace c compared (decide (acceptsTag c)) := by
  cases h with
  | opened comparison _ _ => exact ⟨_, _, rfl, comparison⟩
  | rejected comparison _ => exact ⟨_, [], by simp, comparison⟩

private theorem comparisonSplit (xs : List InstructionObservation) :
    xs.dropLast ++ xs.getLast?.toList = xs := by
  by_cases nonempty : xs = []
  · simp [nonempty]
  · rw [List.getLast?_eq_some_getLast nonempty]
    exact List.dropLast_concat_getLast nonempty

/-- Every observation before the tag branch agrees, even across opposite authentication outcomes. -/
theorem AeadTrace.openPrefix {base} {a b : AeadInvocation base .openPacket} {x y}
    (same : SameAeadLayout a b)
    (gate : gatesRead .openPacket a.text.bytes.size a.capacity = none)
    (left : AeadTrace a x) (right : AeadTrace b y) :
    ∃ key cipher aad data lengths emit compareA compareB afterLeft afterRight,
      AeadKeyTrace a key ∧ CiphertextSetupTrace a cipher ∧ AeadAadTrace a aad ∧
      AeadDataTrace a data ∧ AeadLengthsTrace a lengths ∧ AeadEmitTrace a emit ∧
      VerifyTagTrace a compareA (decide (acceptsTag a)) ∧
      VerifyTagTrace b compareB (decide (acceptsTag b)) ∧ compareA.dropLast = compareB.dropLast ∧
      (let head := aeadGateEvents a ++ key ++ cipher ++ aad ++ data ++ lengths ++ emit ++ compareA.dropLast
       x = head ++ (compareA.getLast?.toList ++ afterLeft) ∧
       y = head ++ (compareB.getLast?.toList ++ afterRight)) := by
  obtain ⟨_, eqA, bodyA⟩ := left.trace
  obtain ⟨_, eqB, bodyB⟩ := right.trace
  have other := same.gates.symm.trans gate
  simp only [gate, other, Option.isSome_none, Bool.false_eq_true, if_false] at bodyA bodyB
  obtain ⟨_, _, _, _, _, _, _, shapeA, keyA, cipherA, aadA, dataA, lenA, emitA, finalA⟩ := bodyA.trace
  obtain ⟨_, _, _, _, _, _, _, shapeB, keyB, cipherB, aadB, dataB, lenB, emitB, finalB⟩ := bodyB.trace
  obtain ⟨compA, restA, tailA, comparisonA⟩ := finalA.openComparison
  obtain ⟨compB, restB, tailB, comparisonB⟩ := finalB.openComparison
  have compared := comparisonA.beforeBranch same comparisonB
  refine ⟨_, _, _, _, _, _, compA, compB, restA ++ aeadLeaveEvents a, restB ++ aeadLeaveEvents b,
    keyA, cipherA, aadA, dataA, lenA, emitA, comparisonA, comparisonB, compared, ?_, ?_⟩
  · have split := comparisonSplit compA
    rw [eqA, shapeA, tailA]
    conv_lhs => rw [← split]
    simp only [List.append_assoc]
  · have split := comparisonSplit compB
    rw [eqB, shapeB, tailB, ← same.gateEvents, ← keyA.public same keyB,
      ← CiphertextSetupTrace.public same cipherA cipherB, ← aadA.public same aadB, ← dataA.public same dataB,
      ← lenA.public same lenB, ← emitA.public same emitB, compared]
    conv_lhs => rw [← split]
    simp only [List.append_assoc]

theorem OpenOutputTrace.public {base a b x y release} (h : @AeadPublic base .openPacket a b release)
    (left : OpenOutputTrace a x) (right : OpenOutputTrace b y) : x = y := by
  obtain ⟨one, s, e, left, pcS, spS, ptrS, loS, hiS⟩ := left.trace
  obtain ⟨two, t, f, right, pcT, spT, ptrT, loT, hiT⟩ := right.trace
  rw [e, f, h.workspace, left.public h right, open_output_events s loS hiS, open_output_events t loT hiT,
    pcS, pcT, spS, spT, ptrS, ptrT, h.workspace, h.output]

theorem AeadTailTrace.public {base mode a b x y} (h : @SameAeadPublic base mode a b)
    (gate : gatesRead mode a.text.bytes.size a.capacity = none)
    (left : AeadTailTrace a x) (right : AeadTailTrace b y) : x = y := by
  cases left with
  | «seal» left =>
    cases right with
    | «seal» right => exact left.public h right
  | opened left accepted leftOutput =>
    have auth := h.authentication rfl rfl gate
    cases right with
    | opened right _ rightOutput => exact congrArg₂ List.append (left.public h auth right) (leftOutput.public h rightOutput)
    | rejected _ failure => exact (failure (auth.mp accepted)).elim
  | rejected left failure =>
    have auth := h.authentication rfl rfl gate
    cases right with
    | opened right accepted _ => exact (failure (auth.mpr accepted)).elim
    | rejected right _ => exact left.public h auth right

theorem AeadAcceptedTrace.public {base mode a b x y} (h : @SameAeadPublic base mode a b)
    (gate : gatesRead mode a.text.bytes.size a.capacity = none)
    (left : AeadAcceptedTrace a x) (right : AeadAcceptedTrace b y) : x = y := by
  obtain ⟨keyS, cipherS, aadS, dataS, lenS, emitS, tailS, e, key, cipher, aad, data, lengths, emit, tail⟩ := left.trace
  obtain ⟨keyT, cipherT, aadT, dataT, lenT, emitT, tailT, f, key', cipher', aad', data', lengths', emit', tail'⟩ := right.trace
  rw [e, f, key.public h key', CiphertextSetupTrace.public h cipher cipher', aad.public h aad', data.public h data',
    lengths.public h lengths', emit.public h emit', tail.public h gate tail']

theorem AeadTrace.public {base mode a b x y} (h : @SameAeadPublic base mode a b)
    (left : AeadTrace a x) (right : AeadTrace b y) : x = y := by
  obtain ⟨one, e, bodyS⟩ := left.trace
  obtain ⟨two, f, bodyT⟩ := right.trace
  rw [e, f, h.gateEvents, h.leaveEvents]
  have same := h.gates
  cases gate : gatesRead mode a.text.bytes.size a.capacity with
  | none =>
    have other := same.symm.trans gate
    simp only [gate, other, Option.isSome_none, Bool.false_eq_true, if_false] at bodyS bodyT
    rw [bodyS.public h gate bodyT]
  | some status =>
    have other := same.symm.trans gate
    simp only [gate, other, Option.isSome_some, if_true] at bodyS bodyT
    rw [bodyS, bodyT]

end Crypto.Poly1305.ARM64
