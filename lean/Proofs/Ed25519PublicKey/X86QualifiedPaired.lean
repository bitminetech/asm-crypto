import Proofs.Ed25519PublicKey.X86QualifiedReturn
import Proofs.Ed25519PointMul.X86Paired
import Proofs.Ed25519PointEncode.X86Paired

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure SamePublic {profile base} (a b : Call profile base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  seed : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  output : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

set_option maxRecDepth 16000 in
private theorem prepareExpand {profile base} (c : Call profile base)
    (env : Environment (scope profile base c.cpu)) (tick : Nat) :
    ∃ (child : Expand.X86_64.Invocation (expandBase base) profile),
      Scheduled profile base c.auth env tick c.cpu (openEvents base c.cpu) child.cpu ∧
      ExpandABI base c.cpu child.cpu ∧ child.authority = c.auth ∧ child.cpu.regs.get .rbx = c.cpu.regs.get .rsi := by
  obtain ⟨front, serial, path, args, result, _, trace, _⟩ := openReplay c.layout c.wrapper c.entry c.live c.canonicalExpand
  obtain ⟨entered, first, wherePC, regs, running, kept⟩ := path.runInCaller c.wrapper env tick
  have stack : entered.regs.get .rsp = c.cpu.regs.get .rsp - 256#64 :=
    (congrArg (fun r => r.get .rsp) regs).trans args.stack
  have abi : ExpandABI base c.cpu entered :=
    ⟨wherePC.trans args.pc, running.trans args.live,
      (congrArg (fun r => r.get .rdi) regs).trans args.seed,
      (congrArg (fun r => r.get .rsi) regs).trans args.result, stack,
      (scheduledReturnWord c.layout args.stack regs kept).trans args.link⟩
  have fresh (i : Fin 32) : entered.mem.read ((seedRegion c.cpu).base + BitVec.ofNat 64 i.val) =
      c.seed[i.val].toBitVec :=
    (first.keepsShared c.layout (.inr (.inl (caller_region_contains_offset _ c.layout.seedValid _ i.isLt)))).trans
      (c.seedBytes i)
  let child := expandCall c.layout abi (c.expander.advance first c.layout) c.seed fresh
  exact ⟨child, trace ▸ first, abi, rfl, (congrArg (fun r => r.get .rbx) regs).trans result⟩

private theorem openEvents_public {profile base} {a b : Call profile base} (same : SamePublic a b) :
    openEvents base a.cpu = openEvents base b.cpu := by
  unfold openEvents save
  rw [same.stack, callerEnter_tracePublic 200#64 7 (a.entry.trans b.entry.symm) same.stack a.live b.live]

set_option maxRecDepth 16000 in
private theorem prepareMultiply {profile base} (c : Call profile base)
    {env : Environment (scope profile base c.cpu)} {tick front expanded}
    (ran : Scheduled profile base c.auth env tick c.cpu front expanded)
    {expand : Expand.X86_64.Invocation (expandBase base) profile}
    (expandABI : ExpandABI base c.cpu expand.cpu) (value : Expand.X86_64.NativeResult expand expanded)
    (saved : expanded.regs.get .rbx = c.cpu.regs.get .rsi) :
    ∃ mul : PointMul.X86_64.Call (mulBase base),
      Scheduled profile base c.auth env tick c.cpu (front ++ multiplyEvents base (c.cpu.regs.get .rsp)) mul.cpu ∧
      MultiplyABI base c.cpu mul.cpu ∧ mul.auth = c.auth ∧
      mul.cpu.regs.get .rbx = c.cpu.regs.get .rsi ∧
      Contained (PointMul.X86_64.borrow (mulBase base) mul.cpu) (scope profile base c.cpu) := by
  have stack := backStack (value.abi.stack.trans (congrArg (· + 8#64) expandABI.stack))
  obtain ⟨middle, entered, setup, abi, rbx, _, trace, _⟩ := multiplyTrajectory c.layout
    (c.wrapper.advance ran c.layout) (value.abi.returnPC.trans expandABI.link) value.abi.live stack
    c.canonicalMultiply env (tick + front.length)
  have prefixRun := ran.append setup
  have point (i : Fin 128) : entered.mem.read ((basePointRegion base).base + BitVec.ofNat 64 i.val) =
      basePointBytes[i.val].toBitVec :=
    (prefixRun.keepsShared c.layout (.inr (.inr (.inl
      (caller_region_contains_offset _ c.point i.val i.isLt))))).trans (c.pointBytes i)
  let mul := multiplyCall c.layout abi (c.multiplier.advance prefixRun c.layout) c.point c.pointRead point
    (c.canonicalWrapper 53 (by decide))
  have original : mul.cpu = entered := rfl
  have auth : mul.auth = c.auth := rfl
  have included : Contained (PointMul.X86_64.borrow (mulBase base) mul.cpu) (scope profile base c.cpu) := by
    rw [original]
    exact mulIncluded c.layout.stackSpace abi.stack abi.scalar abi.point abi.result
  exact ⟨mul, trace ▸ prefixRun, abi, auth, rbx.trans saved, included⟩

set_option maxRecDepth 16000 in
private theorem prepareEncode {profile base} (c : Call profile base)
    {env : Environment (scope profile base c.cpu)} {tick front multiplied}
    (ran : Scheduled profile base c.auth env tick c.cpu front multiplied)
    {mul : PointMul.X86_64.Call (mulBase base)}
    (mulABI : MultiplyABI base c.cpu mul.cpu) (product : PointMul.X86_64.PairedBoundary mul multiplied)
    (output : multiplied.regs.get .rbx = c.cpu.regs.get .rsi) :
    ∃ enc : PointEncode.X86_64.Call (encodeBase base),
      Scheduled profile base c.auth env tick c.cpu (front ++ encodeEvents base (c.cpu.regs.get .rsp)) enc.cpu ∧
      EncodeABI base c.cpu enc.cpu ∧ enc.auth = c.auth ∧
      Contained (PointEncode.X86_64.borrow (encodeBase base) enc.cpu) (scope profile base c.cpu) := by
  have stack := backStack (product.stack.trans (congrArg (· + 8#64) mulABI.stack))
  obtain ⟨middle, entered, setup, abi, _, trace, bytes⟩ := encodeTrajectory c.layout
    (c.wrapper.advance ran c.layout) (product.pc.trans mulABI.link) product.live stack output
    c.canonicalEncode env (tick + front.length)
  have prefixRun := ran.append setup
  have pointLink := c.encodedPointLink abi mulABI bytes
  have formed : PointEncode.WellFormed (PointEncode.X86_64.pointAt entered) :=
    pointLink.symm ▸ product.point
  let enc := encodeCall c.layout abi (c.encoder.advance prefixRun c.layout) formed
    (c.canonicalWrapper 66 (by decide)) c.output c.outputWrite c.outputSeparate
  have original : enc.cpu = entered := rfl
  have auth : enc.auth = c.auth := rfl
  have included : Contained (PointEncode.X86_64.borrow (encodeBase base) enc.cpu) (scope profile base c.cpu) := by
    rw [original]
    exact encodeIncluded c.layout.stackSpace abi.stack abi.point abi.result
  exact ⟨enc, trace ▸ prefixRun, abi, auth, included⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem physicalPaired {profile base} {a b : Call profile base} (same : SamePublic a b)
    (envA : Environment (scope profile base a.cpu)) (envB : Environment (scope profile base b.cpu)) (tick : Nat) :
    ∃ outA outB events, Scheduled profile base a.auth envA tick a.cpu events outA ∧
      Scheduled profile base b.auth envB tick b.cpu events outB := by
  obtain ⟨xa, openA, xaABI, xaAuth, xaRBX⟩ := prepareExpand a envA tick
  obtain ⟨xb, openB, xbABI, xbAuth, xbRBX⟩ := prepareExpand b envB tick
  rw [← openEvents_public same] at openB
  obtain ⟨expanded, cpuA, cpuB, _, expA, expB, resultA, resultB, _, _⟩ := expandPaired a.layout b.layout
    xaABI xbABI xa xb rfl rfl xaAuth xbAuth same.stack same.seed envA envB (tick + (openEvents base a.cpu).length)
  have rbxA : cpuA.regs.get .rbx = a.cpu.regs.get .rsi := (resultA.abi.saved ⟨0, by decide⟩).trans xaRBX
  have rbxB : cpuB.regs.get .rbx = b.cpu.regs.get .rsi := (resultB.abi.saved ⟨0, by decide⟩).trans xbRBX
  obtain ⟨ma, beforeMulA, maABI, maAuth, maRBX, maInside⟩ := prepareMultiply a (openA.append expA) xaABI resultA rbxA
  obtain ⟨mb, beforeMulB, mbABI, mbAuth, mbRBX, mbInside⟩ := prepareMultiply b (openB.append expB) xbABI resultB rbxB
  rw [← same.stack] at beforeMulB
  have mulSame : PointMul.X86_64.SamePublic ma mb := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [maABI.stack, mbABI.stack, same.stack]
    · change ma.cpu.regs.get .rdi = mb.cpu.regs.get .rdi
      rw [maABI.scalar, mbABI.scalar, same.stack]
    · change ma.cpu.regs.get .rsi = mb.cpu.regs.get .rsi
      rw [maABI.point, mbABI.point]
    · change ma.cpu.regs.get .rdx = mb.cpu.regs.get .rdx
      rw [maABI.result, mbABI.result, same.stack]
    · rw [maABI.link, mbABI.link]
  obtain ⟨_, _, multiplied, serialMulA, serialMulB, serialProductA, serialProductB⟩ :=
    PointMul.X86_64.serialPairedBoundary mulSame
  let mulTick := tick + ((openEvents base a.cpu ++ expanded) ++ multiplyEvents base (a.cpu.regs.get .rsp)).length
  obtain ⟨productCPUa, localMulA, productA, mulOwnA⟩ :=
    PointMul.X86_64.scheduleBoundary ma (maInside.environment envA mulTick) serialMulA serialProductA
  obtain ⟨productCPUb, localMulB, productB, mulOwnB⟩ :=
    PointMul.X86_64.scheduleBoundary mb (mbInside.environment envB mulTick) serialMulB serialProductB
  have mulA : Scheduled profile base a.auth envA mulTick ma.cpu multiplied productCPUa := by
    simpa only [maAuth, Nat.add_zero] using Scheduled.ofMul maInside envA mulTick localMulA mulOwnA
  have mulB : Scheduled profile base b.auth envB mulTick mb.cpu multiplied productCPUb := by
    simpa only [mbAuth, Nat.add_zero] using Scheduled.ofMul mbInside envB mulTick localMulB mulOwnB
  obtain ⟨ea, beforeEncodeA, eaABI, eaAuth, eaInside⟩ := prepareEncode a (beforeMulA.append mulA) maABI productA
    ((productA.saved ⟨0, by decide⟩).trans maRBX)
  obtain ⟨eb, beforeEncodeB, ebABI, ebAuth, ebInside⟩ := prepareEncode b (beforeMulB.append mulB) mbABI productB
    ((productB.saved ⟨0, by decide⟩).trans mbRBX)
  rw [← same.stack] at beforeEncodeB
  have encodeSame : PointEncode.X86_64.SamePublic ea.toInvocation eb.toInvocation := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ea.cpu.regs.get .rsp = eb.cpu.regs.get .rsp
      rw [eaABI.stack, ebABI.stack, same.stack]
    · change ea.cpu.regs.get .rdi = eb.cpu.regs.get .rdi
      rw [eaABI.point, ebABI.point, same.stack]
    · change ea.cpu.regs.get .rsi = eb.cpu.regs.get .rsi
      rw [eaABI.result, ebABI.result]
      exact same.output
    · change ea.cpu.mem.readSize .q (ea.cpu.regs.get .rsp) = eb.cpu.mem.readSize .q (eb.cpu.regs.get .rsp)
      rw [eaABI.link, ebABI.link]
  obtain ⟨_, _, encoded, serialEncodeA, serialEncodeB, serialKeyA, serialKeyB⟩ :=
    PointEncode.X86_64.serialPairedResult encodeSame
  let encTick := tick + ((((openEvents base a.cpu ++ expanded) ++
    multiplyEvents base (a.cpu.regs.get .rsp)) ++ multiplied) ++ encodeEvents base (a.cpu.regs.get .rsp)).length
  obtain ⟨keyCPUa, localEncodeA, keyA, keyOwnA⟩ :=
    PointEncode.X86_64.scheduleReference ea (eaInside.environment envA encTick) serialEncodeA serialKeyA
  obtain ⟨keyCPUb, localEncodeB, keyB, keyOwnB⟩ :=
    PointEncode.X86_64.scheduleReference eb (ebInside.environment envB encTick) serialEncodeB serialKeyB
  have encodeA : Scheduled profile base a.auth envA encTick ea.cpu encoded keyCPUa := by
    simpa only [eaAuth, Nat.add_zero] using Scheduled.ofEncode eaInside envA encTick localEncodeA keyOwnA
  have encodeB : Scheduled profile base b.auth envB encTick eb.cpu encoded keyCPUb := by
    simpa only [ebAuth, Nat.add_zero] using Scheduled.ofEncode ebInside envB encTick localEncodeB keyOwnB
  have throughA := beforeEncodeA.append encodeA
  have throughB := beforeEncodeB.append encodeB
  have pcA := keyA.pc.trans eaABI.link
  have pcB := keyB.pc.trans ebABI.link
  have stackA := backStack (keyA.stack.trans (congrArg (· + 8#64) eaABI.stack))
  have stackB := backStack (keyB.stack.trans (congrArg (· + 8#64) ebABI.stack))
  have textA := a.wrapper.advance throughA a.layout
  have textB := b.wrapper.advance throughB b.layout
  have leaveA := leaveReplay a textA pcA keyA.live stackA (incomingLink a throughA)
  have leaveB := leaveReplay b textB pcB keyB.live stackB (incomingLink b throughB)
  rw [← leaveEvents_public (pcA.trans pcB.symm) (stackA.trans ((congrArg (· - 248#64) same.stack).trans stackB.symm))
    keyA.live keyB.live] at leaveB
  let endTick := tick + (((((openEvents base a.cpu ++ expanded) ++
    multiplyEvents base (a.cpu.regs.get .rsp)) ++ multiplied) ++ encodeEvents base (a.cpu.regs.get .rsp)) ++ encoded).length
  obtain ⟨outA, tailA, _, _, _, _⟩ := leaveA.runInCaller textA envA endTick
  obtain ⟨outB, tailB, _, _, _, _⟩ := leaveB.runInCaller textB envB endTick
  exact ⟨outA, outB, _, throughA.append tailA, throughB.append tailB⟩

end Crypto.Ed25519.PublicKey.X86_64.Qualified
