import Proofs.Ed25519PublicKey.RISCV64QualifiedLinkedMemory
import Proofs.Ed25519PublicKey.RISCV64QualifiedValue
import Proofs.SHA512Blocks.MemoryEncoding

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open FePow.RISCV64 (ByteArea)

structure Call (base : Addr) where
  cpu : CPU
  machine : Machine
  board : ScalarBoard machine
  agrees : StateAgrees machine cpu
  entry : cpu.pc = base
  layout : Layout base cpu
  seed : Vector UInt8 32
  seedBytes : ∀ i : Fin 32, cpu.mem.read8 ((seedRegion cpu).base + BitVec.ofNat 64 i.val) =
    seed[i.val].toBitVec
  wrapper : CallerText entryImage base 96 cpu
  expand : ExpandText base cpu
  multiplier : MultiplierText (mulBase base) cpu
  encoder : EncoderText (encodeBase base) cpu
  point : RAMWindow (basePointRegion base).base 128
  pointRead : ∀ p, (basePointRegion base).Contains p → cpu.mem.canRead p 1 = true
  pointBytes : ∀ i : Fin 128, cpu.mem.read8 ((basePointRegion base).base + BitVec.ofNat 64 i.val) =
    basePointBytes[i.val].toBitVec

theorem Owned.append {base root front back}
    (a : Owned (base := base) (root := root) front)
    (b : Owned (base := base) (root := root) back) : Owned (base := base) (root := root) (front ++ back) :=
  fun e h step now => (List.mem_append.mp h).elim (fun seen => a e seen step now) (fun seen => b e seen step now)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem Call.openAndExpand {base} (c : Call base) (env : Environment (scope base c.cpu))
    (tick : Nat) :
    ∃ (child : Expand.RISCV64.Invocation (expandBase base)) (next : Machine) (out : CPU) (events : List (List Access)),
      events.length ≤ 45250 ∧ Run env tick c.machine c.cpu events next out ∧ StateAgrees next out ∧
      SystemRegistersAgree c.machine next ∧ Owned (base := base) (root := c.cpu) events ∧
      ExpandABI base c.cpu child.cpu ∧ child.seed = c.seed ∧ Expand.RISCV64.NativeResult child out ∧
      out.reg 8#5 = c.cpu.reg 11#5 ∧ Saved c.cpu out ∧
      (∀ (r : Crypto.RISCV64.Reg), r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r) := by
  obtain ⟨m, s, front, count, entry, agree, system, granted, args, savedOut, frame, saved, prePlatform, _⟩ :=
    openTrajectory c.layout c.entry c.wrapper env tick c.machine c.board c.agrees
  have seedHeld (p : Addr) (h : (seedRegion c.cpu).Contains p) : (scope base c.cpu).shared p :=
    .inr (.inl h)
  have sourceGrant (p : Addr) (h : (seedRegion c.cpu).Contains p) :
      s.mem.canRead p 1 = true :=
    (entry.keepsSharedRead granted c.layout (seedHeld p h)).trans (c.layout.seedRead p h)
  have initial (i : Fin 32) : s.mem.read8 ((seedRegion c.cpu).base + BitVec.ofNat 64 i.val) =
      c.seed[i.val].toBitVec :=
    (entry.keepsSharedByte granted c.layout (seedHeld _
      (caller_region_contains_offset _ c.layout.seed.noWrap i.val i.isLt))).trans (c.seedBytes i)
  let child := expandCall c.layout args m (c.board.of_system system) agree
    (c.expand.advance entry granted c.layout) frame c.seed sourceGrant initial
  have original : child.cpu = s := rfl
  have childSeed : child.seed = c.seed := rfl
  obtain ⟨back, n, _, out, _, bound, through, _, state, _, systems, _, value, _, grants, _, localGrants, _⟩ :=
    expandPaired c.layout c.layout args args child child original original rfl rfl env env (tick + front.length)
  refine ⟨child, n, out, front ++ back, ?_, entry.append through, state, system.trans systems,
    Owned.append granted grants, original.symm ▸ args, childSeed, value, ?_, ?_, fun r held => (value.platform r held).trans (prePlatform r held)⟩
  · rw [List.length_append, count]
    omega
  · have correct : (Crypto.HMACSHA256.RISCV64.frameSlot 1).register = 8#5 := rfl
    have saved := value.abi.saved ⟨1, by decide⟩
    change out.reg (Crypto.HMACSHA256.RISCV64.frameSlot 1).register =
      child.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot 1).register at saved
    rwa [correct, original, savedOut] at saved
  · apply Run.keepsSaved c.layout through _ (show Saved c.cpu child.cpu from saved)
    intro p held e found a present writes
    have childWrite := (localGrants e found a present).2.1 p writes
    have away := expandAwayFromSave c.layout args p held
    exact away (by simpa only [Expand.RISCV64.Invocation.memory, original] using childWrite)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem Call.throughMultiply {base} (c : Call base) (env : Environment (scope base c.cpu))
    (tick : Nat) :
    ∃ (expand : Expand.RISCV64.Invocation (expandBase base)) (expanded : CPU)
      (mul : PointMul.RISCV64.Call (mulBase base)) (next : Machine) (out : CPU) (events : List (List Access)),
      events.length ≤ 45255 + PointMul.RISCV64.instructionBound ∧
      Run env tick c.machine c.cpu events next out ∧ StateAgrees next out ∧
      SystemRegistersAgree c.machine next ∧ Owned (base := base) (root := c.cpu) events ∧
      ExpandABI base c.cpu expand.cpu ∧ expand.seed = c.seed ∧ Expand.RISCV64.NativeResult expand expanded ∧
      MultiplyABI base c.cpu mul.cpu ∧ PointMul.RISCV64.ReferenceResult mul out ∧
      out.reg 8#5 = c.cpu.reg 11#5 ∧ Saved c.cpu out ∧
      (∀ (r : Crypto.RISCV64.Reg), r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r) ∧
      PointAdd.RISCV64.pointAt mul.cpu (PointMul.RISCV64.inputRegion mul.cpu).base = basePointBytes ∧
      PointMul.RISCV64.scalarAt mul.cpu (PointMul.RISCV64.scalarRegion mul.cpu).base =
        PointMul.RISCV64.scalarAt expanded (expand.cpu.reg 11#5) := by
  obtain ⟨expand, m, src, front, count, through, state, system, owner, args, seed, expansion, savedOutput, savedSlots, prePlatform⟩ :=
    c.openAndExpand env tick
  have initialPC := expansion.abi.returns.trans args.link
  have stack := expansion.abi.stack.trans args.stack
  have even : base.toNat % 2 = 0 := by have := c.layout.baseAligned; omega
  have wrapper := through.text owner c.layout c.wrapper (fun _ h => Or.inl h)
  have position : src.pc = base + BitVec.ofNat 64 (byteLength (Part.leading .multiply)) := by
    rw [initialPC]
    rfl
  have aligned : src.pc.toNat % 2 = 0 := by
    rw [initialPC]
    exact forwardEven base 38 even (by decide)
  let middle := observePolyCode mulCode src
  obtain ⟨n, entered, prep, agrees, systems, owned, pc, regs, bytes⟩ :=
    wrapperTrajectory (part := .multiply) wrapper position aligned (by intro h; contradiction)
      (by intro h; contradiction) (through.frameArea c.layout.stack) env (tick + front.length)
      m (c.board.of_system system) state
  have abi := afterMultiplySetup initialPC stack pc regs
  have prefixRun : Run env tick c.machine c.cpu (front ++ middle) n entered := through.append prep
  have grants := Owned.append owner owned
  have pointIncluded (p : Addr) (h : (basePointRegion base).Contains p) : (scope base c.cpu).shared p :=
    .inr (.inr (.inl h))
  have pointRead (p : Addr) (h : (basePointRegion base).Contains p) : entered.mem.canRead p 1 = true :=
    (prefixRun.keepsSharedRead grants c.layout (pointIncluded p h)).trans (c.pointRead p h)
  have pointBytes (i : Fin 128) : entered.mem.read8 ((basePointRegion base).base + BitVec.ofNat 64 i.val) =
      basePointBytes[i.val].toBitVec :=
    (prefixRun.keepsSharedByte grants c.layout (pointIncluded _
      (caller_region_contains_offset _ c.point.noWrap i.val i.isLt))).trans (c.pointBytes i)
  let mul := multiplyCall c.layout abi (c.multiplier.advance prefixRun grants c.layout) c.point
    pointRead pointBytes (prefixRun.frameArea c.layout.stack)
  have original : mul.cpu = entered := rfl
  have ownedMul : Contained (PointMul.RISCV64.borrow (mulBase base) mul.cpu) (scope base c.cpu) := by
    rw [original]
    exact mulIncluded c.layout.stackFits abi.stack abi.scalar abi.point abi.result
  let atMul := tick + (front ++ middle).length
  let localEnv := ownedMul.environment env atMul
  let mulEnv : mul.Environment :=
    ⟨localEnv.schedule, localEnv.event, localEnv.permitted, n, c.board.of_system (system.trans systems), agrees⟩
  obtain ⟨out, suffix, ⟨next, ran, relation, nativeSystems⟩, bound, result, all⟩ :=
    PointMul.RISCV64.actualResult mul mulEnv
  have scheduled : Run env atMul n entered suffix next out := by
    simpa only [Nat.add_zero] using ownedMul.embed env atMul ran
  have keepOut : out.reg 8#5 = c.cpu.reg 11#5 := by
    have restore := result.saved ⟨1, by decide⟩
    change out.reg 8#5 = entered.reg 8#5 at restore
    have before : entered.reg 8#5 = src.reg 8#5 := by
      have same : entered.reg 8#5 = (execute mulCode src).reg 8#5 :=
        congrArg (fun v => v[8]) regs
      exact same.trans (FePow.RISCV64.execute_keeps_register mulCode src 8#5 (by decide +kernel))
    exact restore.trans (before.trans savedOutput)
  have enteredSlots : Saved c.cpu entered := by
    intro i
    refine (readSaved c.layout src entered (fun p h => ?_) i).trans (savedSlots i)
    have inScope : (scope base c.cpu).protected p := .inr (.inl (c.layout.inside (by decide : 1552 + 104 ≤ 1664) h))
    have byte := bytes p inScope
    change entered.mem.read8 p = (execute mulCode src).mem.read8 p at byte
    rwa [(multiplyArguments src).2.2.2.2.2] at byte
  have newSlots : Saved c.cpu out := by
    apply Run.keepsSaved c.layout scheduled _ enteredSlots
    intro p held e found a present writes
    have childWrite := (all e found a present).2.1 p writes
    exact multiplyAwayFromSave c.layout abi p held (original ▸ childWrite)
  have platform (r : Crypto.RISCV64.Reg) (held : r = 3#5 ∨ r = 4#5) :
      out.reg r = c.cpu.reg r := by
    have equal : entered.reg r = (execute mulCode src).reg r := by
      change entered.reg r = (execute Part.multiply.code src).reg r
      simp only [CPU.reg, regs]
    have constant : (execute mulCode src).reg r = src.reg r := by
      rcases held with rfl | rfl
      all_goals exact FePow.RISCV64.execute_keeps_register mulCode _ _ (by decide +kernel)
    exact (result.platform r held).trans (equal.trans (constant.trans (prePlatform r held)))
  refine ⟨expand, src, mul, next, out, (front ++ middle) ++ suffix, ?_, prefixRun.append scheduled, relation,
    (system.trans systems).trans nativeSystems, Owned.append grants (fun e h a seen => ownedMul.access (all e h a seen)),
    args, seed, expansion, abi, result, keepOut, newSlots, platform, ?_, ?_⟩
  · simp only [List.length_append, middle, observePolyCode_length]
    change front.length + 5 + suffix.length ≤ 45255 + PointMul.RISCV64.instructionBound
    omega
  · have ptr : (PointMul.RISCV64.inputRegion mul.cpu).base = (basePointRegion base).base := abi.point
    rw [ptr]
    apply Vector.ext
    intro i fit
    simp only [PointAdd.RISCV64.pointAt, Vector.getElem_ofFn, original, pointBytes ⟨i, fit⟩]
  · apply Vector.ext
    intro i fit
    have ptr : (PointMul.RISCV64.scalarRegion mul.cpu).base = expand.cpu.reg 11#5 :=
      abi.scalar.trans args.result.symm
    have valid : (Crypto.HMACSHA256.regionSlice (rootFrame c.cpu) 1360 32).Valid :=
      Crypto.HMACSHA256.regionSlice_valid _ _ _ c.layout.stack.ram.noWrap (by change _ ≤ 1664; decide)
    have p : (Crypto.HMACSHA256.regionSlice (rootFrame c.cpu) 1360 32).base =
        (PointMul.RISCV64.scalarRegion mul.cpu).base := by
      rw [ptr, args.result, rootFrame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    have held := caller_region_contains_offset _ valid i fit
    have heldByte : (scope base c.cpu).protected ((PointMul.RISCV64.scalarRegion mul.cpu).base + BitVec.ofNat 64 i) :=
      .inr (.inl (c.layout.inside (by decide : 1360 + 32 ≤ 1664) (p ▸ held)))
    simp only [PointMul.RISCV64.scalarAt, Vector.getElem_ofFn]
    have byte := bytes _ heldByte
    change entered.mem.read8 _ = (execute mulCode src).mem.read8 _ at byte
    rw [(multiplyArguments src).2.2.2.2.2, ptr] at byte
    rw [ptr, original]
    exact congrArg UInt8.ofBitVec byte

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem Call.throughEncode {base} (c : Call base) (env : Environment (scope base c.cpu)) (tick : Nat) :
    ∃ next out events,
      events.length ≤ 45258 + PointMul.RISCV64.instructionBound + PointEncode.RISCV64.instructionBound ∧
      Run env tick c.machine c.cpu events next out ∧ StateAgrees next out ∧ SystemRegistersAgree c.machine next ∧
      Owned (base := base) (root := c.cpu) events ∧ out.pc = base + 62#64 ∧
      out.reg 2#5 = c.cpu.reg 2#5 - 304#64 ∧ Saved c.cpu out ∧
      (∀ (r : Crypto.RISCV64.Reg), r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r) ∧
      FePow.RISCV64.fieldAt out (outputRegion c.cpu).base = rfcPublicKey c.seed := by
  obtain ⟨expand, expanded, mul, m, src, front, count, through, relation, system, owner,
    expandABI, seed, expansion, mulABI, result, savedOutput, savedSlots, prePlatform, basePoint, scalarLink⟩ :=
    c.throughMultiply env tick
  have initialPC := result.pc.trans mulABI.link
  have stack := result.stack.trans mulABI.stack
  have even : base.toNat % 2 = 0 := by have := c.layout.baseAligned; omega
  have wrapper := through.text owner c.layout c.wrapper (fun _ h => Or.inl h)
  have position : src.pc = base + BitVec.ofNat 64 (byteLength (Part.leading .encode)) := by
    rw [initialPC]
    rfl
  have aligned : src.pc.toNat % 2 = 0 := by
    rw [initialPC]
    exact forwardEven base 54 even (by decide)
  let middle := observePolyCode encodeCode src
  obtain ⟨n, entered, prep, agrees, systems, owned, pc, regs, bytes⟩ :=
    wrapperTrajectory (part := .encode) wrapper position aligned (by intro h; contradiction)
      (by intro h; contradiction) (through.frameArea c.layout.stack) env (tick + front.length)
      m (c.board.of_system system) relation
  have abi := afterEncodeSetup initialPC stack savedOutput pc regs
  have prefixRun : Run env tick c.machine c.cpu (front ++ middle) n entered := through.append prep
  have grants := Owned.append owner owned
  have pointLink : PointEncode.RISCV64.pointAt entered =
      PointAdd.RISCV64.pointAt src (PointMul.RISCV64.outputRegion mul.cpu).base := by
    have ptr : (PointEncode.RISCV64.inputRegion entered).base = (PointMul.RISCV64.outputRegion mul.cpu).base :=
      abi.point.trans mulABI.result.symm
    apply Vector.ext
    intro i fit
    have valid : (Crypto.HMACSHA256.regionSlice (rootFrame c.cpu) 1424 128).Valid :=
      Crypto.HMACSHA256.regionSlice_valid _ _ _ c.layout.stack.ram.noWrap (by change _ ≤ 1664; decide)
    have p : (Crypto.HMACSHA256.regionSlice (rootFrame c.cpu) 1424 128).base =
        (PointEncode.RISCV64.inputRegion entered).base := by
      rw [show (PointEncode.RISCV64.inputRegion entered).base = entered.reg 10#5 from rfl, abi.point,
        rootFrame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
      change c.cpu.reg 2#5 - 240#64 = c.cpu.reg 2#5 - 304#64 + 64#64
      bv_omega
    have held := caller_region_contains_offset (Crypto.HMACSHA256.regionSlice (rootFrame c.cpu) 1424 128)
      valid i fit
    have heldByte : (scope base c.cpu).protected ((PointEncode.RISCV64.inputRegion entered).base + BitVec.ofNat 64 i) :=
      .inr (.inl (c.layout.inside (by decide : 1424 + 128 ≤ 1664) (p ▸ held)))
    simp only [PointEncode.RISCV64.pointAt, PointAdd.RISCV64.pointAt, Vector.getElem_ofFn]
    have byte := bytes _ heldByte
    change entered.mem.read8 _ = (execute encodeCode src).mem.read8 _ at byte
    rw [(encodeArguments src).2.2.2.2, ptr] at byte
    rw [ptr]
    exact congrArg UInt8.ofBitVec byte
  have point := pointLink.symm ▸ result.value.choose
  have outputWrite (p : Addr) (h : (outputRegion c.cpu).Contains p) : entered.mem.canWrite p 1 = true := by
    have perm := prefixRun.keepsPermissions (p := p) (.inr (.inr h))
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, BitVec.add_zero, Bool.and_true, perm]
      using c.layout.outputWrite p h
  let enc := encodeCall c.layout abi (c.encoder.advance prefixRun grants c.layout) point
    (prefixRun.frameArea c.layout.stack) outputWrite
  have original : enc.cpu = entered := rfl
  have ownedEnc : Contained (PointEncode.RISCV64.borrow (encodeBase base) enc.cpu) (scope base c.cpu) := by
    rw [original]
    exact encodeIncluded c.layout.stackFits abi.stack abi.point abi.output
  let atEncode := tick + (front ++ middle).length
  let localEnv := ownedEnc.environment env atEncode
  let encEnv : enc.Environment :=
    ⟨localEnv.schedule, localEnv.event, localEnv.permitted, n, c.board.of_system (system.trans systems), agrees⟩
  obtain ⟨out, suffix, ⟨next, ran, state, nativeSystems⟩, bound, value, all⟩ :=
    PointEncode.RISCV64.actual_reference enc encEnv
  have scheduled : Run env atEncode n entered suffix next out := by
    simpa only [Nat.add_zero] using ownedEnc.embed env atEncode ran
  have enteredSlots : Saved c.cpu entered := by
    intro i
    refine (readSaved c.layout src entered (fun p h => ?_) i).trans (savedSlots i)
    have inScope : (scope base c.cpu).protected p := .inr (.inl (c.layout.inside (by decide : 1552 + 104 ≤ 1664) h))
    have byte := bytes p inScope
    change entered.mem.read8 p = (execute encodeCode src).mem.read8 p at byte
    rwa [(encodeArguments src).2.2.2.2] at byte
  have newSlots : Saved c.cpu out := by
    apply Run.keepsSaved c.layout scheduled _ enteredSlots
    intro p held e found a present writes
    have childWrite := (all e found a present).2.1 p writes
    exact encodeAwayFromSave c.layout abi p held (original ▸ childWrite)
  have platform (r : Crypto.RISCV64.Reg) (held : r = 3#5 ∨ r = 4#5) :
      out.reg r = c.cpu.reg r := by
    have equal : entered.reg r = (execute encodeCode src).reg r := by
      change entered.reg r = (execute Part.encode.code src).reg r
      simp only [CPU.reg, regs]
    have constant : (execute encodeCode src).reg r = src.reg r := by
      rcases held with rfl | rfl
      all_goals exact FePow.RISCV64.execute_keeps_register encodeCode _ _ (by decide +kernel)
    exact (value.platform r held).trans (equal.trans (constant.trans (prePlatform r held)))
  refine ⟨next, out, (front ++ middle) ++ suffix, ?_, prefixRun.append scheduled, state,
    (system.trans systems).trans nativeSystems, Owned.append grants (fun e h a seen => ownedEnc.access (all e h a seen)),
    value.pc.trans abi.link, value.stack.trans abi.stack, newSlots, platform, ?_⟩
  · simp only [List.length_append, middle, observePolyCode_length]
    change front.length + 3 + suffix.length ≤
      45258 + PointMul.RISCV64.instructionBound + PointEncode.RISCV64.instructionBound
    omega
  · have correct := nativeValuesAgree expand expansion mul result enc value scalarLink basePoint pointLink
    have target : (PointEncode.RISCV64.outputRegion enc.cpu).base = (outputRegion c.cpu).base := abi.output
    rw [target, seed] at correct
    exact correct

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem leaveTrajectory {base root before} (layout : Layout base root)
    (wrapper : CallerText entryImage base 96 before)
    (pos : before.pc = base + 62#64)
    (stack : before.reg 2#5 = root.reg 2#5 - 304#64)
    (frame : ByteArea before (rootFrame root).base 1664)
    (saved : ∀ i : Fin 13, before.mem.read64 (savedBase root + BitVec.ofNat 64 (8 * i.val)) =
      root.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register)
    (global : before.reg 3#5 = root.reg 3#5) (thread : before.reg 4#5 = root.reg 4#5)
    (env : Environment (scope base root)) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (state : StateAgrees m before) :
    ∃ next out, Run env tick m before (observePolyCode returnCode before) next out ∧ StateAgrees next out ∧
      SystemRegistersAgree m next ∧ Owned (base := base) (root := root) (observePolyCode returnCode before) ∧
      CallerABI root out ∧ ∀ p, (scope base root).protected p → out.mem.read8 p = before.mem.read8 p := by
  have atPC : before.pc = base + BitVec.ofNat 64 (byteLength (Part.leading .leave)) := by
    rw [pos]
    rfl
  have even : before.pc.toNat % 2 = 0 := by
    rw [pos]
    exact forwardEven base 62 (by have := layout.baseAligned; omega) (by decide)
  obtain ⟨next, out, ran, relation, system, owner, pc, regs, bytes⟩ :=
    wrapperTrajectory (part := .leave) wrapper atPC even (by intro h; contradiction) (fun _ => stack)
      frame env tick m board state
  have sp : before.reg 2#5 = reservedStack root 192 := stack
  obtain ⟨abi, mem⟩ := return_abi root before sp layout.linkEven saved global thread
  have reg (r : Crypto.RISCV64.Reg) : out.reg r = (execute returnCode before).reg r := by
    have actual : out.regs = (execute returnCode before).regs := regs
    unfold CPU.reg
    rw [actual]
  refine ⟨next, out, ran, relation, system, owner, ⟨(reg _).trans abi.stack, pc.trans abi.returns,
    (reg _).trans abi.status, fun i => (reg _).trans (abi.saved i), (reg _).trans abi.global,
    (reg _).trans abi.thread⟩, ?_⟩
  intro p held
  exact (bytes p held).trans (congrArg (fun m : Arm64.Memory => m.read8 p) mem)

def bound : Nat := 45274 + PointMul.RISCV64.instructionBound + PointEncode.RISCV64.instructionBound

structure Result {base : Addr} (c : Call base) (out : CPU) : Prop where
  abi : CallerABI c.cpu out
  output : FePow.RISCV64.fieldAt out (outputRegion c.cpu).base = rfcPublicKey c.seed
  shared : ∀ p, (scope base c.cpu).shared p → out.mem.cells p = c.cpu.mem.cells p
  grants : ∀ p, (scope base c.cpu).protected p → out.mem.perm p = c.cpu.mem.perm p

private theorem fieldOfProtected {region : Region} {a b : CPU} (valid : region.Valid)
    (size : region.bytes = 32)
    (bytes : ∀ p, region.Contains p → a.mem.read8 p = b.mem.read8 p) :
    FePow.RISCV64.fieldAt a region.base = FePow.RISCV64.fieldAt b region.base := by
  have word (off : Nat) (fit : off + 8 ≤ 32) :
      a.mem.read64 (region.base + BitVec.ofNat 64 off) =
        b.mem.read64 (region.base + BitVec.ofNat 64 off) := by
    let p := region.base + BitVec.ofNat 64 off
    have same : Crypto.ChaCha20.readBytes a.mem p 8 = Crypto.ChaCha20.readBytes b.mem p 8 := by
      apply Vector.ext
      intro i hi
      have h := caller_region_contains_offset region valid (off + i) (by rw [size]; omega)
      simp only [Crypto.ChaCha20.readBytes, Vector.getElem_ofFn, p]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, bytes _ h]
    rw [← Crypto.SHA512Blocks.read64_ofLE a.mem, ← Crypto.SHA512Blocks.read64_ofLE b.mem, same]
  have zero : a.mem.read64 region.base = b.mem.read64 region.base := by
    simpa only [BitVec.add_zero] using word 0 (by decide)
  have same : Crypto.X25519.Add.RISCV64.memoryWords a region.base =
      Crypto.X25519.Add.RISCV64.memoryWords b region.base := by
    change Crypto.X25519.Add.Words.mk (a.mem.read64 region.base) (a.mem.read64 (region.base + 8#64)) (a.mem.read64 (region.base + 16#64)) (a.mem.read64 (region.base + 24#64)) =
      Crypto.X25519.Add.Words.mk (b.mem.read64 region.base) (b.mem.read64 (region.base + 8#64)) (b.mem.read64 (region.base + 16#64)) (b.mem.read64 (region.base + 24#64))
    rw [zero, word 8 (by decide), word 16 (by decide), word 24 (by decide)]
  exact congrArg Crypto.X25519.Add.Words.bytes same

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem Call.physicalResult {base} (c : Call base) (env : Environment (scope base c.cpu)) (tick : Nat) :
    ∃ next out events, events.length ≤ bound ∧ Run env tick c.machine c.cpu events next out ∧
      StateAgrees next out ∧ SystemRegistersAgree c.machine next ∧
      Owned (base := base) (root := c.cpu) events ∧ Result c out := by
  obtain ⟨m, before, front, count, ran, state, system, owner, pos, stack, saved, platform, value⟩ :=
    c.throughEncode env tick
  obtain ⟨next, out, tail, relation, systems, ownership, abi, bytes⟩ :=
    leaveTrajectory c.layout (ran.text owner c.layout c.wrapper (fun _ h => .inl h)) pos stack
      (ran.frameArea c.layout.stack) saved (platform 3#5 (.inl rfl)) (platform 4#5 (.inr rfl))
      env (tick + front.length) m (c.board.of_system system) state
  have whole : Run env tick c.machine c.cpu (front ++ observePolyCode returnCode before) next out := ran.append tail
  have owned := Owned.append owner ownership
  refine ⟨next, out, _, ?_, whole, relation, system.trans systems, owned,
    ⟨abi, ?_, fun _ shared => whole.keepsShared owned c.layout.sharedSeparate shared,
      fun _ held => whole.keepsPermissions held⟩⟩
  · simp only [bound, List.length_append, observePolyCode_length]
    change front.length + 16 ≤ _
    omega
  · exact (fieldOfProtected c.layout.output.noWrap rfl (fun p h => bytes p (.inr (.inr h)))).trans value

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
