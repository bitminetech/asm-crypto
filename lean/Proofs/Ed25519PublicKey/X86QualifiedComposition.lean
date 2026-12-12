import Proofs.Ed25519PublicKey.X86QualifiedLinkedFrames
import Proofs.Ed25519PublicKey.X86QualifiedValue

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_valid stackRegion_slice)
open PointAdd.X86_64 (pointAt)
open Crypto.HMACSHA256.X86_64 (frame_saved_word frame_saved_memory)

structure Call (profile : LinkProfile) (base : Val) where
  cpu : Cpu
  auth : Authority
  layout : Layout profile base cpu auth
  entry : cpu.rip = base
  live : cpu.ms = none
  seed : Vector UInt8 32
  seedBytes : ∀ i : Fin 32, cpu.mem.read ((seedRegion cpu).base + BitVec.ofNat 64 i.val) =
    seed[i.val].toBitVec
  wrapper : WrapperText base cpu auth
  expander : ExpandText profile base cpu auth
  multiplier : MultiplierText (mulBase base) cpu auth
  encoder : EncoderText (encodeBase base) cpu auth
  point : (basePointRegion base).Valid
  pointRead : ∀ p, (basePointRegion base).Contains p → auth.readable p
  pointBytes : ∀ i : Fin 128, cpu.mem.read ((basePointRegion base).base + BitVec.ofNat 64 i.val) =
    basePointBytes[i.val].toBitVec
  output : (outputRegion cpu).Valid
  outputWrite : ∀ p, (outputRegion cpu).Contains p → auth.writable p
  outputSeparate : (outputRegion cpu).Disjoint (rootFrame cpu)
  callerLink : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  callerLinkValid : (callerReturn cpu).Valid
  callerLinkRead : ∀ p, (callerReturn cpu).Contains p → auth.readable p

theorem Call.canonicalWrapper {profile base} (c : Call profile base) (off : Nat) (fit : off < 89) :
    canonical (base + BitVec.ofNat 64 off) = true := by
  exact c.layout.canonical _ (.inl (.inl (caller_region_contains_offset _ c.wrapper.valid off fit)))

theorem Call.canonicalExpand {profile base} (c : Call profile base) :
    canonical (expandBase base) = true := by
  apply c.layout.canonical
  refine .inl (.inr (.inr (.inr (.inr (.inl ?_)))))
  have h := caller_region_contains_offset _ c.expander.rootRegion 0 (by change 0 < byteLength (Expand.X86_64.expandImage profile); cases profile <;> decide +kernel)
  simpa only [BitVec.add_zero] using h

theorem Call.canonicalMultiply {profile base} (c : Call profile base) :
    canonical (mulBase base) = true :=
  c.layout.canonical _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    (.inl ⟨0, by decide +kernel, (BitVec.add_zero _).symm⟩)))))))))

theorem Call.canonicalEncode {profile base} (c : Call profile base) :
    canonical (encodeBase base) = true := by
  apply c.layout.canonical
  have region : (PointEncode.X86_64.encoderRegion (encodeBase base)).Contains (encodeBase base) := by
    have h := caller_region_contains_offset _ c.encoder.rootValid 0
      (by change 0 < byteLength PointEncode.X86_64.encodeImage; decide +kernel)
    simpa only [BitVec.add_zero] using h
  exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl region)))))))))

theorem backStack {sp returned : Val} (h : returned = sp - 256#64 + 8#64) :
    returned = sp - 248#64 := by rw [h]; bv_omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem Call.openAndExpand {profile base} (c : Call profile base)
    (env : Environment (scope profile base c.cpu)) (tick : Nat) :
    ∃ (child : Expand.X86_64.Invocation (expandBase base) profile) (out : Cpu) (events : List Event),
      events.length ≤ 25044 ∧ Scheduled profile base c.auth env tick c.cpu events out ∧
      ExpandABI base c.cpu child.cpu ∧ child.seed = c.seed ∧
      Expand.X86_64.NativeResult child out ∧ out.regs.get .rbx = c.cpu.regs.get .rsi ∧ Saved c.cpu out := by
  obtain ⟨front, serial, path, args, result, count, _, saves⟩ := openReplay c.layout c.wrapper c.entry c.live c.canonicalExpand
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
  obtain ⟨back, out, _, bound, ran, _, value, _, owned, _⟩ := expandPaired c.layout c.layout abi abi
    child child rfl rfl rfl rfl rfl rfl env env (tick + front.length)
  have rbx : out.regs.get .rbx = c.cpu.regs.get .rsi := by
    have eq : out.regs.get .rbx = entered.regs.get .rbx := value.abi.saved ⟨0, by decide⟩
    exact eq.trans ((congrArg (fun r => r.get .rbx) regs).trans result)
  have initial : Saved c.cpu (savedCaller c.cpu) := by
    intro i
    rw [(saved_caller_effect c.cpu c.live).2.2.2, ← frame_saved_memory .entry]
    exact frame_saved_word .entry c.cpu i
  have current : Saved c.cpu entered := initial.transfer c.layout (fun p held =>
    (kept p (savedProtected c.layout held)).trans
      (saves p (by rw [← callSlotBase c.layout]; exact savedCallDistance c.layout held)))
  have final := ran.keepsSaved c.layout (fun p held e seen wrote =>
    expandAwaySave c.layout abi held ((owned e seen).2.1 p wrote)) current
  exact ⟨child, out, front ++ back, by rw [List.length_append, count]; omega,
    first.append ran, abi, rfl, value, rbx, final⟩

private theorem Call.slotProtected {profile base} (c : Call profile base) {off size : Nat}
    (fit : off + size ≤ 1416) {p : Val} (h : (regionSlice (rootFrame c.cpu) off size).Contains p) :
    (scope profile base c.cpu).protected p :=
  .inr (.inl (regionSlice_inside _ _ _ (stackRegion_valid _ _ c.layout.stackSpace) fit p h))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem Call.throughMultiply {profile base} (c : Call profile base)
    (env : Environment (scope profile base c.cpu)) (tick : Nat) :
    ∃ (expand : Expand.X86_64.Invocation (expandBase base) profile) (expanded : Cpu)
      (mul : PointMul.X86_64.Call (mulBase base)) (out : Cpu) (events : List Event),
      events.length ≤ 903739 ∧ Scheduled profile base c.auth env tick c.cpu events out ∧
      ExpandABI base c.cpu expand.cpu ∧ expand.seed = c.seed ∧ Expand.X86_64.NativeResult expand expanded ∧
      MultiplyABI base c.cpu mul.cpu ∧ PointMul.X86_64.SerialResult mul out ∧
      out.regs.get .rbx = c.cpu.regs.get .rsi ∧ Saved c.cpu out ∧
      PointMul.X86_64.scalarAt mul.cpu (PointMul.X86_64.scalarRegion mul.cpu).base =
        PointMul.X86_64.scalarAt expanded (expand.cpu.regs.get .rsi) ∧
      pointAt mul.cpu (PointMul.X86_64.inputRegion mul.cpu).base = basePointBytes := by
  obtain ⟨expand, expanded, front, count, ran, expandABI, seed, value, saved, saves⟩ := c.openAndExpand env tick
  have stack := backStack (value.abi.stack.trans (congrArg (· + 8#64) expandABI.stack))
  obtain ⟨middle, entered, setup, abi, rbx, middleCount, _, bytes⟩ := multiplyTrajectory c.layout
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
  let atMul := tick + (front ++ middle).length
  obtain ⟨out, suffix, path, suffixCount, product, owned⟩ :=
    PointMul.X86_64.actualResult mul (included.environment env atMul)
  have child : Scheduled profile base c.auth env atMul entered suffix out := by
    simpa only [auth, original, Nat.add_zero] using Scheduled.ofMul included env atMul path owned
  have enteredSaved : Saved c.cpu entered := saves.transfer c.layout (fun p held =>
    bytes p (savedProtected c.layout held) (savedCallDistance c.layout held))
  have final := child.keepsSaved c.layout (fun p held e seen wrote =>
    multiplyAwaySave c.layout abi held ((owned e seen).2.1 p wrote)) enteredSaved
  refine ⟨expand, expanded, mul, out, (front ++ middle) ++ suffix, ?_, prefixRun.append child,
    expandABI, seed, value, abi, product, ?_, final, ?_, ?_⟩
  · simp only [List.length_append, middleCount]
    omega
  · have restore : out.regs.get .rbx = entered.regs.get .rbx := product.saved ⟨0, by decide⟩
    exact restore.trans (rbx.trans saved)
  · have ptr : (PointMul.X86_64.scalarRegion mul.cpu).base = expand.cpu.regs.get .rsi :=
      abi.scalar.trans expandABI.result.symm
    have slot : (regionSlice (rootFrame c.cpu) 1168 32).base = expand.cpu.regs.get .rsi := by
      rw [expandABI.result, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    have valid := regionSlice_valid (rootFrame c.cpu) 1168 32 (stackRegion_valid _ _ c.layout.stackSpace) (by change _ ≤ 1416; decide)
    apply Vector.ext
    intro i fit
    let p := expand.cpu.regs.get .rsi + BitVec.ofNat 64 i
    have held : (scope profile base c.cpu).protected p := c.slotProtected (off := 1168) (size := 32)
      (by decide) (by change (regionSlice (rootFrame c.cpu) 1168 32).Contains (expand.cpu.regs.get .rsi + BitVec.ofNat 64 i); rw [← slot]; exact caller_region_contains_offset _ valid i fit)
    have addr : p - (callSlot c.cpu).base = BitVec.ofNat 64 (8 + i) := by
      dsimp only [p]
      rw [expandABI.result, callSlotBase c.layout, BitVec.ofNat_add]
      bv_omega
    have distance : (p - (callSlot c.cpu).base).toNat = 8 + i := by
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have away : 8 ≤ (p - (callSlot c.cpu).base).toNat := distance.symm ▸ Nat.le_add_right 8 i
    simp only [PointMul.X86_64.scalarAt, Vector.getElem_ofFn]
    rw [ptr, original]
    exact congrArg UInt8.ofBitVec (bytes p held away)
  · have ptr : (PointMul.X86_64.inputRegion mul.cpu).base = (basePointRegion base).base := abi.point
    rw [ptr]
    apply Vector.ext
    intro i fit
    simp only [pointAt, Vector.getElem_ofFn, original, point ⟨i, fit⟩]

theorem Call.encodedPointLink {profile base} (c : Call profile base) {multiplied entered mulCPU : Cpu}
    (abi : EncodeABI base c.cpu entered) (mulABI : MultiplyABI base c.cpu mulCPU)
    (bytes : ∀ p, (scope profile base c.cpu).protected p → 8 ≤ (p - (callSlot c.cpu).base).toNat →
      entered.mem.read p = multiplied.mem.read p) :
    PointEncode.X86_64.pointAt entered = pointAt multiplied (PointMul.X86_64.outputRegion mulCPU).base := by
  have ptr : (PointEncode.X86_64.inputRegion entered).base =
      (PointMul.X86_64.outputRegion mulCPU).base := abi.point.trans mulABI.result.symm
  have slot : (regionSlice (rootFrame c.cpu) 1232 128).base = (PointEncode.X86_64.inputRegion entered).base := by
    rw [show (PointEncode.X86_64.inputRegion entered).base = entered.regs.get .rdi from rfl,
      abi.point, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    bv_omega
  have valid := regionSlice_valid (rootFrame c.cpu) 1232 128 (stackRegion_valid _ _ c.layout.stackSpace) (by change _ ≤ 1416; decide)
  apply Vector.ext
  intro i fit
  let p := (PointEncode.X86_64.inputRegion entered).base + BitVec.ofNat 64 i
  have held : (scope profile base c.cpu).protected p := c.slotProtected (off := 1232) (size := 128)
    (by decide) (by
      change (regionSlice (rootFrame c.cpu) 1232 128).Contains
        ((PointEncode.X86_64.inputRegion entered).base + BitVec.ofNat 64 i)
      rw [← slot]
      exact caller_region_contains_offset _ valid i fit)
  have addr : p - (callSlot c.cpu).base = BitVec.ofNat 64 (72 + i) := by
    change entered.regs.get .rdi + BitVec.ofNat 64 i - (callSlot c.cpu).base = _
    rw [abi.point, callSlotBase c.layout, BitVec.ofNat_add]
    bv_omega
  have distance : (p - (callSlot c.cpu).base).toNat = 72 + i := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have away : 8 ≤ (p - (callSlot c.cpu).base).toNat := by rw [distance]; omega
  simp only [PointEncode.X86_64.pointAt, pointAt, Vector.getElem_ofFn]
  rw [← ptr]
  exact congrArg UInt8.ofBitVec (bytes p held away)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem Call.throughEncode {profile base} (c : Call profile base)
    (env : Environment (scope profile base c.cpu)) (tick : Nat) :
    ∃ out events, events.length ≤ 903742 + PointEncode.X86_64.instructionBound ∧
      Scheduled profile base c.auth env tick c.cpu events out ∧ out.rip = base + 66#64 ∧ out.ms = none ∧
      out.regs.get .rsp = c.cpu.regs.get .rsp - 248#64 ∧ Saved c.cpu out ∧
      FePow.X86_64.fieldAt out (outputRegion c.cpu).base = rfcPublicKey c.seed := by
  obtain ⟨expand, expanded, mul, multiplied, front, count, ran, expandABI, seed, value, mulABI, product,
    output, saves, scalarLink, originalPoint⟩ := c.throughMultiply env tick
  have stack := backStack (product.stack.trans (congrArg (· + 8#64) mulABI.stack))
  obtain ⟨middle, entered, setup, abi, middleCount, _, bytes⟩ := encodeTrajectory c.layout
    (c.wrapper.advance ran c.layout) (product.pc.trans mulABI.link) product.live stack output
    c.canonicalEncode env (tick + front.length)
  have prefixRun := ran.append setup
  have pointLink := c.encodedPointLink abi mulABI bytes
  have formed : PointEncode.WellFormed (PointEncode.X86_64.pointAt entered) :=
    pointLink.symm ▸ product.result.choose
  let enc := encodeCall c.layout abi (c.encoder.advance prefixRun c.layout) formed
    (c.canonicalWrapper 66 (by decide)) c.output c.outputWrite c.outputSeparate
  have original : enc.cpu = entered := rfl
  have auth : enc.auth = c.auth := rfl
  have included : Contained (PointEncode.X86_64.borrow (encodeBase base) enc.cpu) (scope profile base c.cpu) := by
    rw [original]
    exact encodeIncluded c.layout.stackSpace abi.stack abi.point abi.result
  let atEncode := tick + (front ++ middle).length
  obtain ⟨out, suffix, path, suffixCount, result, owned⟩ :=
    PointEncode.X86_64.actual_reference enc (included.environment env atEncode)
  have child : Scheduled profile base c.auth env atEncode entered suffix out := by
    simpa only [auth, original, Nat.add_zero] using Scheduled.ofEncode included env atEncode path owned
  have enteredSaved : Saved c.cpu entered := saves.transfer c.layout (fun p held =>
    bytes p (savedProtected c.layout held) (savedCallDistance c.layout held))
  have final := child.keepsSaved c.layout (fun p held e seen wrote =>
    encodeAwaySave c.layout abi c.outputSeparate held ((owned e seen).2.1 p wrote)) enteredSaved
  refine ⟨out, (front ++ middle) ++ suffix, ?_, prefixRun.append child,
    result.pc.trans abi.link, result.live, backStack (result.stack.trans (congrArg (· + 8#64) abi.stack)), final, ?_⟩
  · simp only [List.length_append, middleCount]
    omega
  · have correct := nativeValuesAgree expand value mul product enc result scalarLink originalPoint pointLink
    have target : (PointEncode.X86_64.outputRegion enc.cpu).base = (outputRegion c.cpu).base := abi.result
    rw [target, seed] at correct
    exact correct

end Crypto.Ed25519.PublicKey.X86_64.Qualified
