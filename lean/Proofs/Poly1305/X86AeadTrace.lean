import Proofs.Poly1305.X86AeadPublic
import Proofs.Poly1305.X86AeadSerial

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

set_option maxHeartbeats 7000000
set_option linter.constructorNameAsVariable false

theorem AeadPublic.state {base mode a b release} (same : @AeadPublic base mode a b release) :
    aeadStatePtr a.cpu = aeadStatePtr b.cpu := by rw [aeadStatePtr, aeadStatePtr, same.workspace]

theorem AeadPublic.tag {base mode a b release} (same : @AeadPublic base mode a b release) :
    aeadTagAddress a.cpu = aeadTagAddress b.cpu := by rw [aeadTagAddress, aeadTagAddress, same.workspace]

theorem AeadPublic.tagAddress {base mode a b release} (same : @AeadPublic base mode a b release) :
    tagPayload a = tagPayload b := by rw [tagPayload, tagPayload, same.count, same.ciphertext]

theorem GateTrace.public {base mode a b x y release} (same : @AeadPublic base mode a b release)
    (left : GateTrace a x) (right : GateTrace b y) : x = y := by
  cases mode
  · exact SealGateTrace.public same left right
  · exact OpenGateTrace.public same left right

set_option maxRecDepth 8192 in
theorem InitializedTrace.public {base mode a b x y release} (same : @AeadPublic base mode a b release)
    (left : InitializedTrace a x) (right : InitializedTrace b y) : x = y := by
  obtain ⟨ga, ka, ba, ia, la, ha, _, gateA, keyA, blockA, initA, leafA⟩ := left.parts
  obtain ⟨gb, kb, bb, ib, lb, hb, _, gateB, keyB, blockB, initB, leafB⟩ := right.parts
  rw [same.workspace, same.key, same.nonce] at blockA
  rw [same.workspace] at keyA
  rw [same.workspace, same.state] at leafA
  rw [ha, hb, gateA.public same gateB, keyA.public keyB (key_fragment mode), blockA.public blockB,
    initA.public initB (init_fragment mode), leafA.public leafB (fun a b same => init_public_trace a b same)]

theorem InitializedTrace.cost {base mode} {call : AeadInvocation base mode} {events}
    (trace : InitializedTrace call events) : events.length ≤ 2500 := by
  obtain ⟨g, k, b, i, l, eq, gate, _, key, block, ini, leaf⟩ := trace.parts
  have limit := block.cost
  rw [eq, List.length_append, List.length_append, List.length_append, List.length_append,
    key.cost, ini.cost, leaf.cost]
  have fixed : aeadBlockArgs.length + aeadInitArgs.length + initImage.code.length ≤ 400 := by decide +kernel
  omega

theorem CiphertextSetupTrace.public {base mode a b x y release} (same : @AeadPublic base mode a b release)
    (left : CiphertextSetupTrace a x) (right : CiphertextSetupTrace b y) : x = y := by
  cases mode
  · obtain ⟨argsA, runA, eqA, setupA, bodyA⟩ := left
    obtain ⟨argsB, runB, eqB, setupB, bodyB⟩ := right
    simp only [cipherTraceData, same.text, same.workspace] at setupA
    rw [same.workspace, same.key, same.nonce, same.source, same.target, same.count] at bodyA
    rw [eqA, eqB, setupA.public setupB (cipher_args_checked .seal), bodyA.public bodyB]
  · exact left.trans right.symm

theorem CiphertextSetupTrace.cost {base mode} {call : AeadInvocation base mode} {events}
    (trace : CiphertextSetupTrace call events) : events.length ≤
      60 + (if mode = .seal then 2000 * ((cipherCount call + 63) / 64) else 0) := by
  cases mode
  · obtain ⟨a, b, eq, setup, body⟩ := trace
    have limit := body.cost
    simp only [eq, List.length_append, setup.cost]
    have setupLength : (cipherArgs .seal).length ≤ 31 := by decide +kernel
    change (cipherArgs .seal).length + b.length ≤ 60 + 2000 * ((cipherCount call + 63) / 64)
    omega
  · have nil : events = [] := trace
    simp only [nil, List.length_nil, Nat.zero_le]

theorem RecordTrace.public {base mode a b x y release} (same : @AeadPublic base mode a b release)
    (left : RecordTrace a x) (right : RecordTrace b y) : x = y := by
  have dataEq : recordTraceData a = recordTraceData b := by
    cases mode <;> simp only [recordTraceData, same.workspace, same.text]
  unfold RecordTrace at left right
  rw [dataEq] at left
  exact left.public right (record_checked mode)

theorem AuthStartTrace.public {base mode a b x y release} (same : @AeadPublic base mode a b release)
    (left : AuthStartTrace a x) (right : AuthStartTrace b y) : x = y := by
  obtain ⟨_, _, _, eqA, initialA, dataA, recordA⟩ := left.parts
  obtain ⟨_, _, _, eqB, initialB, dataB, recordB⟩ := right.parts
  rw [eqA, eqB, initialA.public same initialB, dataA.public same dataB, recordA.public same recordB]

theorem AuthStartTrace.cost {base mode} {call : AeadInvocation base mode} {events}
    (trace : AuthStartTrace call events) : events.length ≤
      2600 + (if mode = .seal then 2000 * ((cipherCount call + 63) / 64) else 0) := by
  obtain ⟨_, _, _, eq, initial, contents, record⟩ := trace.parts
  have start := initial.cost
  have tail := contents.cost
  have limit : (recordCipher mode).length ≤ 40 := by cases mode <;> decide +kernel
  rw [eq, List.length_append, List.length_append, FragmentTrace.cost record]
  omega

private theorem absorb_data {base mode a b release} (same : @AeadPublic base mode a b release) (part : AbsorbPart) :
    absorbTraceData a part = absorbTraceData b part := by
  cases part <;> simp only [absorbTraceData, same.workspace, same.associated]

private theorem absorb_source {base mode a b release} (same : @AeadPublic base mode a b release) (part : AbsorbPart) :
    absorbTraceSource a part = absorbTraceSource b part := by
  cases part
  · simp only [absorbTraceSource, aadAddress, aeadPayload, same.associated, same.aadOffset]
  · exact same.ciphertext
  · simp only [absorbTraceSource, lengthsAddress, same.workspace]

private theorem absorb_size {base mode a b release} (same : @AeadPublic base mode a b release) (part : AbsorbPart) :
    absorbTraceSize a part = absorbTraceSize b part := by
  cases part <;> simp only [absorbTraceSize, same.count, same.aadCount]

theorem AbsorbTrace.public {base mode a b x y u v release} (same : @AeadPublic base mode a b release)
    {part : AbsorbPart} (left : AbsorbTrace a part x y) (right : AbsorbTrace b part u v) : x = u ∧ y = v := by
  have args := left.arguments
  have body := left.call
  rw [absorb_data same part] at args
  rw [same.workspace, same.state, absorb_source same part, absorb_size same part] at body
  exact ⟨args.public right.arguments (absorb_fragment mode part), body.public right.call⟩

theorem AuthenticationTrace.public {base mode a b x y u v release} (same : @AeadPublic base mode a b release)
    (left : AuthenticationTrace a x y) (right : AuthenticationTrace b u v) (before : x = u) : y = v := by
  obtain ⟨_, _, _, _, _, _, l, la, lc, ll⟩ := left.parts
  obtain ⟨_, _, _, _, _, _, r, ra, rc, rl⟩ := right.parts
  obtain ⟨a0, a1⟩ := la.public same ra
  obtain ⟨c0, c1⟩ := lc.public same rc
  obtain ⟨l0, l1⟩ := ll.public same rl
  rw [l, r, before, a0, a1, c0, c1, l0, l1]

theorem AuthenticationTrace.cost {base mode} {call : AeadInvocation base mode} {first events}
    (trace : AuthenticationTrace call first events) :
    events.length ≤ first.length + 3000 + 160 * call.aad.bytes.size + 160 * cipherCount call := by
  obtain ⟨_, _, _, _, _, _, eq, aad, ct, sizes⟩ := trace.parts
  have a := aad.call.cost
  have c := ct.call.cost
  have l := sizes.call.cost
  change _ ≤ 160 * call.aad.bytes.size + 31 at a
  change _ ≤ 160 * cipherCount call + 31 at c
  change _ ≤ 160 * 16 + 31 at l
  rw [eq]
  simp only [List.length_append, aad.arguments.cost, ct.arguments.cost, sizes.arguments.cost]
  have fixed : (absorbArgs .associated).length + (absorbArgs .ciphertext).length +
      (absorbArgs .lengths).length ≤ 100 := by decide +kernel
  omega

set_option maxRecDepth 8192 in
theorem AeadTagTrace.public {base mode a b x y release} (same : @AeadPublic base mode a b release)
    (left : AeadTagTrace a x) (right : AeadTagTrace b y) : x = y := by
  obtain ⟨_, _, _, _, eqA, startA, authA, argsA, leafA⟩ := left.parts
  obtain ⟨_, _, _, _, eqB, startB, authB, argsB, leafB⟩ := right.parts
  rw [same.workspace, same.state, same.tag] at leafA
  rw [eqA, eqB, authA.public same authB (startA.public same startB),
    argsA.public argsB (emit_fragment mode), leafA.public leafB (fun a b same => emit_public_trace a b same)]

theorem AeadTagTrace.cost {base mode} {call : AeadInvocation base mode} {events}
    (trace : AeadTagTrace call events) : events.length ≤ 5800 + 160 * call.aad.bytes.size + 160 * cipherCount call +
      (if mode = .seal then 2000 * ((cipherCount call + 63) / 64) else 0) := by
  obtain ⟨_, _, _, _, eq, start, auth, args, emit⟩ := trace.parts
  have pref := start.cost
  have absorption := auth.cost
  have fixed : aeadEmitArgs.length + emitImage.code.length ≤ 190 := by decide +kernel
  rw [eq, List.length_append, List.length_append, args.cost, emit.cost]
  omega

theorem VerifyTrace.public {base a b x y release} (same : @AeadPublic base .openPacket a b release)
    (left : VerifyTrace a x) (right : VerifyTrace b y) : x = y := by
  have fragment := left.fragment
  rw [same.workspace, same.tag, same.tagAddress] at fragment
  exact fragment.public right.fragment (show checkFragment decryptInstructions 0x12b verifyTag = true by decide +kernel)

theorem VerifyTrace.cost {base} {call : AeadInvocation base .openPacket} {events}
    (trace : VerifyTrace call events) : events.length ≤ 40 := by
  rw [FragmentTrace.cost trace.fragment]
  decide +kernel

theorem SealFinishTrace.public {base a b x y release} (same : @AeadPublic base .seal a b release)
    (left : SealFinishTrace a x) (right : SealFinishTrace b y) : x = y := by
  unfold SealFinishTrace at left right
  dsimp only at left right
  rw [same.output, same.tag, same.tagAddress] at left
  exact left.public right (show checkFragment encryptInstructions 0x152 sealOutput = true by decide +kernel)

theorem SealFinishTrace.cost {base} {call : AeadInvocation base .seal} {events}
    (trace : SealFinishTrace call events) : events.length ≤ 40 := by
  rw [FragmentTrace.cost trace]
  decide +kernel

theorem OpenOutputTrace.public {base a b x y release} (same : @AeadPublic base .openPacket a b release)
    (left : OpenOutputTrace a x) (right : OpenOutputTrace b y) : x = y := by
  unfold OpenOutputTrace at left right
  dsimp only at left right
  rw [same.output] at left
  exact left.public right (show checkFragment decryptInstructions 0x191 openOutput = true by decide +kernel)

theorem OpenFinishTrace.public {base a b x y} (same : @SameAeadPublic base .openPacket a b)
    (gate : aeadGate .openPacket a.text.bytes.size a.capacity = none)
    (left : OpenFinishTrace a x) (right : OpenFinishTrace b y) : x = y := by
  obtain ⟨vA, argA, cipherA, headerA, eqA, verifyA, tailA⟩ := left.parts
  obtain ⟨vB, argB, cipherB, headerB, eqB, verifyB, tailB⟩ := right.parts
  have route : opensAuthenticated a ↔ opensAuthenticated b := same.authenticates rfl rfl gate
  rw [eqA, eqB, verifyA.public same verifyB]
  by_cases authentic : opensAuthenticated a
  · obtain ⟨setupA, xorA, endA⟩ := if_pos authentic ▸ tailA
    obtain ⟨setupB, xorB, endB⟩ := if_pos (route.mp authentic) ▸ tailB
    simp only [cipherTraceData, same.workspace] at setupA
    rw [same.workspace, same.key, same.nonce, same.source, same.target, same.count] at xorA
    rw [setupA.public setupB (cipher_args_checked .openPacket), xorA.public xorB, endA.public same endB]
  · obtain ⟨eq1, eq2, eq3⟩ := if_neg authentic ▸ tailA
    obtain ⟨eq4, eq5, eq6⟩ := if_neg (fun b => authentic (route.mpr b)) ▸ tailB
    rw [eq1, eq2, eq3, eq4, eq5, eq6]

theorem OpenFinishTrace.cost {base} {call : AeadInvocation base .openPacket} {events}
    (trace : OpenFinishTrace call events) : events.length ≤ 160 + 2000 * ((cipherCount call + 63) / 64) := by
  obtain ⟨verify, args, cipher, output, eq, comparison, tail⟩ := trace.parts
  have verification := comparison.cost
  rw [eq]
  simp only [List.length_append]
  by_cases authentic : opensAuthenticated call
  · obtain ⟨setup, xor, finish⟩ := if_pos authentic ▸ tail
    have bound := xor.cost
    rw [setup.cost, FragmentTrace.cost finish]
    have fixed : (cipherArgs .openPacket).length + openOutput.length ≤ 80 := by decide +kernel
    omega
  · obtain ⟨args, cipher, output⟩ := if_neg authentic ▸ tail
    simp only [args, cipher, output, List.length_nil, Nat.add_zero]
    omega

theorem ExitTrace.public {base mode a b x y} (same : @SameAeadPublic base mode a b)
    (left : ExitTrace a x) (right : ExitTrace b y) : x = y := by
  have l := left.path
  have r := right.path
  rw [← same.gate] at r
  cases gate : aeadGate mode a.text.bytes.size a.capacity with
  | some code =>
    rw [gate] at l r
    exact l.2.public same r.2
  | none =>
    rw [gate] at l r
    obtain ⟨_, _, ea, ha, fa⟩ := l
    obtain ⟨_, _, eb, hb, fb⟩ := r
    rw [ea, eb, ha.public same hb]
    cases mode
    · rw [SealFinishTrace.public same fa fb]
    · rw [OpenFinishTrace.public same gate fa fb]

theorem ReturnTrace.public {base mode a b x y} (same : @SameAeadPublic base mode a b)
    (left : ReturnTrace a x) (right : ReturnTrace b y) : x = y := by
  unfold ReturnTrace at left right
  rw [same.workspace] at left
  exact left.public right (exit_fragment mode)

theorem AeadTrace.public {base mode a b x y} (same : @SameAeadPublic base mode a b)
    (left : AeadTrace a x) (right : AeadTrace b y) : x = y := by
  obtain ⟨_, _, eqA, headA, _, tailA⟩ := left.parts
  obtain ⟨_, _, eqB, headB, _, tailB⟩ := right.parts
  rw [eqA, eqB, headA.public same headB, tailA.public same tailB]


/-- Both first-return traces have the same complete tag-comparison prefix.
The first observation after this prefix may reveal the authentication decision. -/
theorem AeadTrace.openPrefix {base} {a b : AeadInvocation base .openPacket} {x y}
    (same : SameAeadLayout a b)
    (gate : aeadGate .openPacket a.text.bytes.size a.capacity = none)
    (left : AeadTrace a x) (right : AeadTrace b y) :
    ∃ tagged verified afterLeft afterRight,
      AeadTagTrace a tagged ∧ AeadTagTrace b tagged ∧
      VerifyTrace a verified ∧ VerifyTrace b verified ∧
      x = (tagged ++ verified) ++ afterLeft ∧ y = (tagged ++ verified) ++ afterRight := by
  obtain ⟨_, retA, eqA, exitA, _, _⟩ := left.parts
  obtain ⟨_, retB, eqB, exitB, _, _⟩ := right.parts
  have pathA := exitA.path
  have pathB := exitB.path
  rw [gate] at pathA
  rw [← same.gate, gate] at pathB
  obtain ⟨tagA, finishA, appendA, tagsA, lastA⟩ := pathA
  obtain ⟨tagB, finishB, appendB, tagsB, lastB⟩ := pathB
  obtain ⟨verifyA, argsA, cipherA, headerA, lastEqA, checksA, _⟩ := lastA.parts
  obtain ⟨verifyB, argsB, cipherB, headerB, lastEqB, checksB, _⟩ := lastB.parts
  have tagsEqual := tagsA.public same tagsB
  have checksEqual := checksA.public same checksB
  subst tagB
  subst verifyB
  refine ⟨tagA, verifyA, argsA ++ cipherA ++ headerA ++ retA, argsB ++ cipherB ++ headerB ++ retB,
    tagsA, tagsB, checksA, checksB, ?_, ?_⟩
  · simp only [eqA, appendA, lastEqA, List.append_assoc]
  · simp only [eqB, appendB, lastEqB, List.append_assoc]

def aeadStepBound {base mode} (call : AeadInvocation base mode) : Nat :=
  6200 + 160 * call.aad.bytes.size + 160 * cipherCount call + 2000 * ((cipherCount call + 63) / 64)

theorem AeadTrace.cost {base mode} {call : AeadInvocation base mode} {events}
    (trace : AeadTrace call events) : events.length ≤ aeadStepBound call := by
  obtain ⟨_, _, eq, inside, epilogue, _⟩ := trace.parts
  rw [eq, List.length_append, epilogue]
  have path := inside.path
  cases gate : aeadGate mode call.text.bytes.size call.capacity with
  | some code =>
    rw [gate] at path
    unfold aeadStepBound
    omega
  | none =>
    rw [gate] at path
    obtain ⟨_, _, shape, tag, finish⟩ := path
    rw [shape, List.length_append]
    have pref := tag.cost
    cases mode
    · have last := SealFinishTrace.cost finish
      change _ ≤ 5800 + 160 * call.aad.bytes.size + 160 * cipherCount call +
        2000 * ((cipherCount call + 63) / 64) at pref
      unfold aeadStepBound
      omega
    · have last := OpenFinishTrace.cost finish
      change _ ≤ 5800 + 160 * call.aad.bytes.size + 160 * cipherCount call at pref
      unfold aeadStepBound
      omega

end Crypto.Poly1305.X86_64
