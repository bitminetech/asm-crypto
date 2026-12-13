import Proofs.Poly1305.RISCV64AeadPublic
import Proofs.Poly1305.RISCV64AeadSerial

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Access)
open Crypto.HMACSHA256 (BorrowedNative)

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
  rw [ha, hb, gateA.public same gateB, keyA.public keyB (by change (publicPath aeadBlockArgs [2#5]).isSome = true; decide +kernel), blockA.public blockB,
    initA.public initB (by decide +kernel), leafA.public leafB (by change (publicPath _ [1#5, 2#5, 11#5, 10#5]).isSome = true; decide +kernel)]

theorem InitializedTrace.cost {base mode} {call : AeadInvocation base mode} {events}
    (trace : InitializedTrace call events) : events.length ≤ 2500 := by
  obtain ⟨g, k, b, i, l, eq, gateCost, _, key, block, ini, leaf⟩ := trace.parts
  have computed := block.cost
  rw [eq, List.length_append, List.length_append, List.length_append, List.length_append,
    key.cost, ini.cost, leaf.cost]
  have fixed : aeadBlockArgs.length + aeadInitArgs.length + initProgram.length ≤ 400 := by decide +kernel
  omega

theorem CiphertextSetupTrace.public {base mode a b x y release} (same : @AeadPublic base mode a b release)
    (left : CiphertextSetupTrace a x) (right : CiphertextSetupTrace b y) : x = y := by
  cases mode
  · obtain ⟨argsA, runA, eqA, setupA, bodyA⟩ := left
    obtain ⟨argsB, runB, eqB, setupB, bodyB⟩ := right
    simp only [cipherTraceRegisters, same.text, same.workspace] at setupA
    rw [same.workspace, same.key, same.nonce, same.source, same.target, same.count] at bodyA
    rw [eqA, eqB, setupA.public setupB (by rfl), bodyA.public bodyB]
  · change FragmentTrace openCipherRecord _ [(19#5, (aeadText a.cpu a.text).base)] x at left
    rw [same.text] at left
    exact left.public right (by rfl)

theorem CiphertextSetupTrace.cost {base mode} {call : AeadInvocation base mode} {events}
    (trace : CiphertextSetupTrace call events) : events.length ≤
      60 + (if mode = .seal then 1901 * ((cipherCount call + 63) / 64) else 0) := by
  cases mode
  · obtain ⟨a, b, eq, setup, body⟩ := trace
    have huge := body.cost
    simp only [eq, List.length_append, setup.cost]
    change 11 + b.length ≤ 60 + 1901 * ((cipherCount call + 63) / 64)
    omega
  · have ready : FragmentTrace openCipherRecord _ _ events := trace
    rw [ready.cost]
    change openCipherRecord.length ≤ 60
    decide

theorem AuthStartTrace.public {base mode a b x y release} (same : @AeadPublic base mode a b release)
    (left : AuthStartTrace a x) (right : AuthStartTrace b y) : x = y := by
  obtain ⟨_, _, eqA, initialA, dataA⟩ := left.parts
  obtain ⟨_, _, eqB, initialB, dataB⟩ := right.parts
  rw [eqA, eqB, initialA.public same initialB, dataA.public same dataB]

theorem AuthStartTrace.cost {base mode} {call : AeadInvocation base mode} {events}
    (trace : AuthStartTrace call events) : events.length ≤
      2560 + (if mode = .seal then 1901 * ((cipherCount call + 63) / 64) else 0) := by
  obtain ⟨_, _, eq, initial, contents⟩ := trace.parts
  have start := initial.cost
  have tail := contents.cost
  rw [eq, List.length_append]
  omega

private theorem absorb_registers {base mode a b release} (same : @AeadPublic base mode a b release) (part : AbsorbPart) :
    absorbTraceRegisters a part = absorbTraceRegisters b part := by
  cases part <;> simp only [absorbTraceRegisters, same.workspace, same.associated]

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
  rw [absorb_registers same part] at args
  rw [same.workspace, same.state, absorb_source same part, absorb_size same part] at body
  have checked : (publicPath (absorbArgs part) ((absorbTraceRegisters b part).map Prod.fst)).isSome = true := by
    cases part <;> rfl
  exact ⟨args.public right.arguments checked, body.public right.call⟩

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
    events.length ≤ first.length + 2900 + 160 * call.aad.bytes.size + 160 * cipherCount call := by
  obtain ⟨_, _, _, _, _, _, eq, aad, ct, sizes⟩ := trace.parts
  have a := aad.call.cost
  have c := ct.call.cost
  have l := sizes.call.cost
  change _ ≤ 160 * call.aad.bytes.size + 18 at a
  change _ ≤ 160 * cipherCount call + 18 at c
  change _ ≤ 160 * 16 + 18 at l
  rw [eq]
  simp only [List.length_append, aad.arguments.cost, ct.arguments.cost, sizes.arguments.cost]
  change _ + 8 + _ + 7 + _ + 10 + _ ≤ _
  omega

set_option maxRecDepth 8192 in
theorem AeadTagTrace.public {base mode a b x y release} (same : @AeadPublic base mode a b release)
    (left : AeadTagTrace a x) (right : AeadTagTrace b y) : x = y := by
  obtain ⟨_, _, _, _, eqA, startA, authA, argsA, leafA⟩ := left.parts
  obtain ⟨_, _, _, _, eqB, startB, authB, argsB, leafB⟩ := right.parts
  rw [same.workspace, same.state, same.tag] at leafA
  rw [eqA, eqB, authA.public same authB (startA.public same startB),
    argsA.public argsB (by decide +kernel), leafA.public leafB (by change (publicPath _ [1#5, 2#5, 10#5, 11#5]).isSome = true; decide +kernel)]

theorem AeadTagTrace.cost {base mode} {call : AeadInvocation base mode} {events}
    (trace : AeadTagTrace call events) : events.length ≤ 5600 + 160 * call.aad.bytes.size + 160 * cipherCount call +
      (if mode = .seal then 1901 * ((cipherCount call + 63) / 64) else 0) := by
  obtain ⟨_, _, _, _, eq, start, auth, args, emit⟩ := trace.parts
  have pref := start.cost
  have absorption := auth.cost
  have fixed : aeadEmitArgs.length + emitProgram.length ≤ 130 := by decide +kernel
  rw [eq, List.length_append, List.length_append, args.cost, emit.cost]
  omega

theorem VerifyTrace.public {base a b x y release} (same : @AeadPublic base .openPacket a b release)
    (left : VerifyTrace a x) (right : VerifyTrace b y) : x = y := by
  obtain ⟨_, _, eqA, startA, branchA, _⟩ := left.parts
  obtain ⟨_, _, eqB, startB, branchB, _⟩ := right.parts
  rw [eqA, eqB, startA.public startB (by decide +kernel), branchA.public branchB (by decide +kernel) (fun _ => rfl),
    same.tag, same.tagAddress]

theorem VerifyTrace.cost {base} {call : AeadInvocation base .openPacket} {events}
    (trace : VerifyTrace call events) : events.length = 149 := by
  obtain ⟨_, _, eq, start, branch, _⟩ := trace.parts
  rw [eq, List.length_append, List.length_append, start.cost, branch.cost]
  rfl

theorem SealFinishTrace.public {base a b x y release} (same : @AeadPublic base .seal a b release)
    (left : SealFinishTrace a x) (right : SealFinishTrace b y) : x = y := by
  obtain ⟨_, _, eqA, startA, headerA⟩ := left.parts
  obtain ⟨_, _, eqB, startB, headerB⟩ := right.parts
  rw [same.output] at headerA
  rw [eqA, eqB, startA.public startB (by decide +kernel), headerA.public headerB (by rfl), same.tag, same.tagAddress]

theorem SealFinishTrace.cost {base} {call : AeadInvocation base .seal} {events}
    (trace : SealFinishTrace call events) : events.length = 119 := by
  obtain ⟨_, _, eq, start, header⟩ := trace.parts
  rw [eq, List.length_append, List.length_append, start.cost, header.cost]
  rfl

set_option maxHeartbeats 7000000 in
theorem OpenFinishTrace.public {base a b x y} (same : @SameAeadPublic base .openPacket a b)
    (gate : aeadGate .openPacket a.text.bytes.size a.capacity = none)
    (left : OpenFinishTrace a x) (right : OpenFinishTrace b y) : x = y := by
  obtain ⟨vA, argsA, cipherA, headerA, eqA, verifyA, tailA⟩ := left.parts
  obtain ⟨vB, argsB, cipherB, headerB, eqB, verifyB, tailB⟩ := right.parts
  have route : opensAuthenticated a ↔ opensAuthenticated b := same.authenticates rfl rfl gate
  rw [eqA, eqB, verifyA.public same verifyB]
  by_cases authentic : opensAuthenticated a
  · obtain ⟨setupA, xorA, endA⟩ := if_pos authentic ▸ tailA
    obtain ⟨setupB, xorB, endB⟩ := if_pos (route.mp authentic) ▸ tailB
    rw [same.workspace, same.key, same.nonce, same.source, same.target, same.count] at xorA
    simp only [cipherTraceRegisters, same.workspace] at setupA
    rw [same.output] at endA
    rw [setupA.public setupB (by rfl), xorA.public xorB, endA.public endB (by rfl)]
  · obtain ⟨eq1, eq2, eq3⟩ := if_neg authentic ▸ tailA
    obtain ⟨eq4, eq5, eq6⟩ := if_neg (fun b => authentic (route.mpr b)) ▸ tailB
    rw [eq1, eq2, eq3, eq4, eq5, eq6]

set_option maxHeartbeats 7000000 in
theorem OpenFinishTrace.cost {base} {call : AeadInvocation base .openPacket} {events}
    (trace : OpenFinishTrace call events) : events.length ≤ 225 + 1901 * ((cipherCount call + 63) / 64) := by
  obtain ⟨verify, args, cipher, header, eq, comparison, tail⟩ := trace.parts
  rw [eq]
  simp only [List.length_append, comparison.cost]
  by_cases authentic : opensAuthenticated call
  · obtain ⟨setup, xor, finish⟩ := if_pos authentic ▸ tail
    have bound := xor.cost
    rw [setup.cost, finish.cost]
    change 149 + 9 + cipher.length + 4 ≤ _
    omega
  · obtain ⟨args, cipher, header⟩ := if_neg authentic ▸ tail
    simp only [args, cipher, header, List.length_nil, Nat.add_zero]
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

theorem AeadTrace.public {base mode a b x y} (same : @SameAeadPublic base mode a b)
    (left : AeadTrace a x) (right : AeadTrace b y) : x = y := by
  obtain ⟨_, _, eqA, headA, _, tailA⟩ := left.parts
  obtain ⟨_, _, eqB, headB, _, tailB⟩ := right.parts
  rw [same.workspace] at tailA
  rw [eqA, eqB, headA.public same headB, tailA.public tailB (by rfl) (fun _ => rfl)]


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
  6000 + 160 * call.aad.bytes.size + 160 * cipherCount call + 1901 * ((cipherCount call + 63) / 64)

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
      change _ ≤ 5600 + 160 * call.aad.bytes.size + 160 * cipherCount call +
        1901 * ((cipherCount call + 63) / 64) at pref
      unfold aeadStepBound
      omega
    · have last := OpenFinishTrace.cost finish
      change _ ≤ 5600 + 160 * call.aad.bytes.size + 160 * cipherCount call at pref
      unfold aeadStepBound
      omega

end Crypto.Poly1305.RISCV64
