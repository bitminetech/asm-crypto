import Proofs.Ed25519PublicKey.RISCV64QualifiedComposition
import Proofs.Ed25519PointMul.RISCV64Paired
import Proofs.Ed25519PointEncode.RISCV64Paired

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure SamePublic {base : Addr} (a b : Call base) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  source : a.cpu.reg 10#5 = b.cpu.reg 10#5
  output : a.cpu.reg 11#5 = b.cpu.reg 11#5
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5

private theorem flowSP {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    PublicFlow [0, 2] s t := by
  refine ⟨pc, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact PointMul.RISCV64.zeroReg _ _
  · exact sp

private theorem flowOutput {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (out : s.reg 8#5 = t.reg 8#5) : PublicFlow [0, 2, 8] s t := by
  refine ⟨pc, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact PointMul.RISCV64.zeroReg _ _
  · exact sp
  · exact out

structure Stage {base : Addr} (c : Call base) (env : Environment (scope base c.cpu)) (tick : Nat)
    (events : List (List Access)) (m : Machine) (s : CPU) : Prop where
  ran : Run env tick c.machine c.cpu events m s
  state : StateAgrees m s
  system : SystemRegistersAgree c.machine m
  owner : Owned (base := base) (root := c.cpu) events

theorem Stage.append {base : Addr} {c : Call base} {env : Environment (scope base c.cpu)} {tick events m s}
    (pre : Stage c env tick events m s) {more n t} (next : Run env (tick + events.length) m s more n t)
    (state : StateAgrees n t) (system : SystemRegistersAgree m n)
    (owner : Owned (base := base) (root := c.cpu) more) :
    Stage c env tick (events ++ more) n t :=
  ⟨pre.ran.append next, state, pre.system.trans system, Owned.append pre.owner owner⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem openForExpand {base : Addr} (c : Call base) (env : Environment (scope base c.cpu))
    (tick : Nat) :
    ∃ (child : Expand.RISCV64.Invocation (expandBase base)) (m : Machine),
      Stage c env tick (openEvents c.cpu) m child.cpu ∧
      ExpandABI base c.cpu child.cpu ∧ child.cpu.reg 8#5 = c.cpu.reg 11#5 ∧ child.machine = m := by
  obtain ⟨m, s, front, _, entry, agree, system, granted, args, savedOut, frame, _, _, equality⟩ :=
    openTrajectory c.layout c.entry c.wrapper env tick c.machine c.board c.agrees
  have sourceGrant (p : Addr) (h : (seedRegion c.cpu).Contains p) :
      s.mem.canRead p 1 = true :=
    (entry.keepsSharedRead granted c.layout (.inr (.inl h))).trans (c.layout.seedRead p h)
  have initial (i : Fin 32) : s.mem.read8 ((seedRegion c.cpu).base + BitVec.ofNat 64 i.val) =
      c.seed[i.val].toBitVec :=
    (entry.keepsSharedByte granted c.layout (.inr (.inl
      (caller_region_contains_offset _ c.layout.seed.noWrap i.val i.isLt)))).trans (c.seedBytes i)
  let child := expandCall c.layout args m (c.board.of_system system) agree
    (c.expand.advance entry granted c.layout) frame c.seed sourceGrant initial
  exact ⟨child, m, equality ▸ (⟨entry, agree, system, granted⟩ : Stage c env tick front m s), args, savedOut, rfl⟩

structure AfterExpand {base : Addr} (c : Call base) (s : CPU) : Prop where
  pc : s.pc = base + 38#64
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 304#64
  result : s.reg 8#5 = c.cpu.reg 11#5

private theorem afterExpand {base : Addr} {c : Call base} {child : Expand.RISCV64.Invocation (expandBase base)}
    {out : CPU} (abi : ExpandABI base c.cpu child.cpu) (saved : child.cpu.reg 8#5 = c.cpu.reg 11#5)
    (post : Expand.RISCV64.NativeResult child out) : AfterExpand c out :=
  ⟨post.abi.returns.trans abi.link, post.abi.stack.trans abi.stack,
    (show out.reg 8#5 = child.cpu.reg 8#5 from post.abi.saved ⟨1, by decide⟩).trans saved⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2600000 in
private theorem pairedExpand {base : Addr} {a b : Call base} (same : SamePublic a b)
    (envA : Environment (scope base a.cpu)) (envB : Environment (scope base b.cpu)) (tick : Nat) :
    ∃ m n u v events, Stage a envA tick events m u ∧ Stage b envB tick events n v ∧
      AfterExpand a u ∧ AfterExpand b v := by
  obtain ⟨first, m, left, argsA, savedA, machineA⟩ := openForExpand a envA tick
  obtain ⟨second, n, right, argsB, savedB, machineB⟩ := openForExpand b envB tick
  have common := openEvents_public (a.entry.trans b.entry.symm) same.stack
  have right' : Stage b envB tick (openEvents a.cpu) n second.cpu := common.symm ▸ right
  obtain ⟨back, nextA, nextB, outA, outB, _, ranA, ranB, stateA, stateB,
    sysA, sysB, valueA, valueB, ownerA, ownerB, _, _⟩ :=
    expandPaired a.layout b.layout argsA argsB first second rfl rfl same.stack same.source
      envA envB (tick + (openEvents a.cpu).length)
  exact ⟨_, _, _, _, _, left.append (machineA ▸ ranA) stateA (machineA ▸ sysA) ownerA,
    right'.append (machineB ▸ ranB) stateB (machineB ▸ sysB) ownerB,
    afterExpand argsA savedA valueA, afterExpand argsB savedB valueB⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem openForMultiply {base : Addr} {c : Call base}
    {env : Environment (scope base c.cpu)} {tick front m s}
    (pre : Stage c env tick front m s) (after : AfterExpand c s) :
    ∃ (mul : PointMul.RISCV64.Call (mulBase base)) (n : Machine),
      Stage c env tick (front ++ observePolyCode mulCode s) n mul.cpu ∧ MultiplyABI base c.cpu mul.cpu ∧
      mul.cpu.reg 8#5 = c.cpu.reg 11#5 := by
  have even : base.toNat % 2 = 0 := by have := c.layout.baseAligned; omega
  have wrapper := pre.ran.text pre.owner c.layout c.wrapper (fun _ h => Or.inl h)
  have position : s.pc = base + BitVec.ofNat 64 (byteLength (Part.leading .multiply)) := by rw [after.pc]; rfl
  have aligned : s.pc.toNat % 2 = 0 := by rw [after.pc]; exact forwardEven base 38 even (by decide)
  obtain ⟨n, entered, prep, agrees, systems, owned, pc, regs, _⟩ :=
    wrapperTrajectory (part := .multiply) wrapper position aligned (by intro h; contradiction)
      (by intro h; contradiction) (pre.ran.frameArea c.layout.stack) env (tick + front.length)
      m (c.board.of_system pre.system) pre.state
  have abi := afterMultiplySetup after.pc after.stack pc regs
  have whole := pre.append prep agrees systems owned
  have includePoint (p : Addr) (h : (basePointRegion base).Contains p) : (scope base c.cpu).shared p :=
    .inr (.inr (.inl h))
  have pointRead (p : Addr) (h : (basePointRegion base).Contains p) : entered.mem.canRead p 1 = true :=
    (whole.ran.keepsSharedRead whole.owner c.layout (includePoint p h)).trans (c.pointRead p h)
  have pointBytes (i : Fin 128) : entered.mem.read8 ((basePointRegion base).base + BitVec.ofNat 64 i.val) =
      basePointBytes[i.val].toBitVec :=
    (whole.ran.keepsSharedByte whole.owner c.layout (includePoint _
      (caller_region_contains_offset _ c.point.noWrap i.val i.isLt))).trans (c.pointBytes i)
  let mul := multiplyCall c.layout abi (c.multiplier.advance whole.ran whole.owner c.layout) c.point pointRead pointBytes
    (whole.ran.frameArea c.layout.stack)
  have track : entered.reg 8#5 = (execute mulCode s).reg 8#5 := congrArg (fun r => r[8]) regs
  exact ⟨mul, n, whole, abi, track.trans ((FePow.RISCV64.execute_keeps_register _ _ _ (by decide +kernel)).trans after.result)⟩

structure AfterMultiply {base : Addr} (c : Call base) (s : CPU) : Prop where
  pc : s.pc = base + 54#64
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 304#64
  result : s.reg 8#5 = c.cpu.reg 11#5
  point : PointEncode.WellFormed (PointAdd.RISCV64.pointAt s (c.cpu.reg 2#5 - 304#64 + 64#64))

private theorem afterMultiply {base : Addr} {c : Call base} {mul : PointMul.RISCV64.Call (mulBase base)}
    {out : CPU} (abi : MultiplyABI base c.cpu mul.cpu) (saved : mul.cpu.reg 8#5 = c.cpu.reg 11#5)
    (post : PointMul.RISCV64.ReferenceResult mul out) : AfterMultiply c out :=
  ⟨post.pc.trans abi.link, post.stack.trans abi.stack,
    (show out.reg 8#5 = mul.cpu.reg 8#5 from post.saved ⟨1, by decide⟩).trans saved,
    (show (PointMul.RISCV64.outputRegion mul.cpu).base = _ from abi.result) ▸ post.value.choose⟩

private theorem executeMultiply {base : Addr} {c : Call base}
    {env : Environment (scope base c.cpu)} {tick prior m} {mul : PointMul.RISCV64.Call (mulBase base)}
    (pre : Stage c env tick prior m mul.cpu) (abi : MultiplyABI base c.cpu mul.cpu)
    {events out} (path : PointMul.RISCV64.Trace (mulBase base) mul.cpu mul.start events out)
    (value : PointMul.RISCV64.MachineResult mul out) :
    ∃ next result, Stage c env tick (prior ++ events) next result ∧ PointMul.RISCV64.ReferenceResult mul result := by
  have owned : Contained (PointMul.RISCV64.borrow (mulBase base) mul.cpu) (scope base c.cpu) :=
    mulIncluded c.layout.stackFits abi.stack abi.scalar abi.point abi.result
  let atMul := tick + prior.length
  let localEnv := owned.environment env atMul
  let callEnv : mul.Environment := ⟨localEnv.schedule, localEnv.event, localEnv.permitted, m,
    c.board.of_system pre.system, pre.state⟩
  obtain ⟨result, ⟨next, ran, state, systems⟩, post, rights⟩ :=
    PointMul.RISCV64.scheduledResult mul callEnv path value
  have actual : Run env atMul m mul.cpu events next result := by
    simpa only [Nat.add_zero] using owned.embed env atMul ran
  exact ⟨next, result, pre.append actual state systems (fun e h a seen => owned.access (rights e h a seen)), post⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2600000 in
private theorem pairedMultiply {base : Addr} {a b : Call base} (same : SamePublic a b)
    (envA : Environment (scope base a.cpu)) (envB : Environment (scope base b.cpu)) (tick : Nat) :
    ∃ m n u v events, Stage a envA tick events m u ∧ Stage b envB tick events n v ∧
      AfterMultiply a u ∧ AfterMultiply b v := by
  obtain ⟨m, n, s, t, front, left, right, afterA, afterB⟩ := pairedExpand same envA envB tick
  obtain ⟨mulA, _, startA, abiA, savedA⟩ := openForMultiply left afterA
  obtain ⟨mulB, _, startB, abiB, savedB⟩ := openForMultiply right afterB
  have sp := afterA.stack.trans ((congrArg (· - 304#64) same.stack).trans afterB.stack.symm)
  have e := observed (code := mulCode) (flowSP (afterA.pc.trans afterB.pc.symm) sp) (by decide +kernel)
  have startB' := (congrArg (front ++ ·) e).symm ▸ startB
  have pub : PointMul.RISCV64.SamePublic mulA mulB := ⟨abiA.stack.trans ((congrArg (· - 304#64) same.stack).trans abiB.stack.symm),
    abiA.scalar.trans ((congrArg (· - 304#64) same.stack).trans abiB.scalar.symm),
    abiA.point.trans abiB.point.symm, abiA.result.trans ((congrArg (fun x => x - 304#64 + 64#64) same.stack).trans abiB.result.symm),
    abiA.link.trans abiB.link.symm⟩
  obtain ⟨_, _, tail, pathA, pathB, _, valueA, valueB⟩ := PointMul.RISCV64.serialPairedResult pub
  obtain ⟨m, u, runA, postA⟩ := executeMultiply startA abiA pathA valueA
  obtain ⟨n, v, runB, postB⟩ := executeMultiply startB' abiB pathB valueB
  exact ⟨m, n, u, v, _, runA, runB, afterMultiply abiA savedA postA, afterMultiply abiB savedB postB⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2600000 in
private theorem openForEncode {base : Addr} {c : Call base}
    {env : Environment (scope base c.cpu)} {tick front m s}
    (pre : Stage c env tick front m s) (after : AfterMultiply c s) :
    ∃ (enc : PointEncode.RISCV64.Call (encodeBase base)) (n : Machine),
      Stage c env tick (front ++ observePolyCode encodeCode s) n enc.cpu ∧ EncodeABI base c.cpu enc.cpu := by
  have even : base.toNat % 2 = 0 := by have := c.layout.baseAligned; omega
  have wrapper := pre.ran.text pre.owner c.layout c.wrapper (fun _ h => Or.inl h)
  have position : s.pc = base + BitVec.ofNat 64 (byteLength (Part.leading .encode)) := by rw [after.pc]; rfl
  have aligned : s.pc.toNat % 2 = 0 := by rw [after.pc]; exact forwardEven base 54 even (by decide)
  obtain ⟨n, entered, prep, agrees, systems, owned, pc, regs, bytes⟩ :=
    wrapperTrajectory (part := .encode) wrapper position aligned (by intro h; contradiction)
      (by intro h; contradiction) (pre.ran.frameArea c.layout.stack) env (tick + front.length)
      m (c.board.of_system pre.system) pre.state
  have abi := afterEncodeSetup after.pc after.stack after.result pc regs
  have whole := pre.append prep agrees systems owned
  have pointLink : PointEncode.RISCV64.pointAt entered =
      PointAdd.RISCV64.pointAt s (c.cpu.reg 2#5 - 304#64 + 64#64) := by
    have ptr : (PointEncode.RISCV64.inputRegion entered).base = c.cpu.reg 2#5 - 304#64 + 64#64 := abi.point
    apply Vector.ext
    intro i fit
    have valid : (Crypto.HMACSHA256.regionSlice (rootFrame c.cpu) 1424 128).Valid :=
      Crypto.HMACSHA256.regionSlice_valid _ _ _ c.layout.stack.ram.noWrap (by change _ ≤ 1664; decide)
    have p : (Crypto.HMACSHA256.regionSlice (rootFrame c.cpu) 1424 128).base =
        (PointEncode.RISCV64.inputRegion entered).base := by
      rw [ptr, rootFrame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
      change c.cpu.reg 2#5 - 240#64 = c.cpu.reg 2#5 - 304#64 + 64#64
      bv_omega
    have held := caller_region_contains_offset (Crypto.HMACSHA256.regionSlice (rootFrame c.cpu) 1424 128)
      valid i fit
    have heldByte : (scope base c.cpu).protected ((PointEncode.RISCV64.inputRegion entered).base + BitVec.ofNat 64 i) :=
      .inr (.inl (c.layout.inside (by decide : 1424 + 128 ≤ 1664) (p ▸ held)))
    simp only [PointEncode.RISCV64.pointAt, PointAdd.RISCV64.pointAt, Vector.getElem_ofFn]
    have byte := bytes _ heldByte
    change entered.mem.read8 _ = (execute encodeCode s).mem.read8 _ at byte
    rw [(encodeArguments s).2.2.2.2, ptr] at byte
    rw [ptr]
    exact congrArg UInt8.ofBitVec byte
  have point := pointLink.symm ▸ after.point
  have write (p : Addr) (h : (outputRegion c.cpu).Contains p) : entered.mem.canWrite p 1 = true := by
    have perm := whole.ran.keepsPermissions (p := p) (.inr (.inr h))
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, BitVec.add_zero, Bool.and_true, perm]
      using c.layout.outputWrite p h
  let enc := encodeCall c.layout abi (c.encoder.advance whole.ran whole.owner c.layout) point
    (whole.ran.frameArea c.layout.stack) write
  exact ⟨enc, n, whole, abi⟩

structure AfterEncode {base : Addr} (c : Call base) (s : CPU) : Prop where
  pc : s.pc = base + 62#64
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 304#64

private theorem executeEncode {base : Addr} {c : Call base}
    {env : Environment (scope base c.cpu)} {tick prior m} {enc : PointEncode.RISCV64.Call (encodeBase base)}
    (pre : Stage c env tick prior m enc.cpu) (abi : EncodeABI base c.cpu enc.cpu)
    {events out} (path : BorrowedSailTrace (PointEncode.RISCV64.borrow (encodeBase base) enc.toInvocation.cpu).protected
      enc.toInvocation.cpu events out) (value : PointEncode.RISCV64.EncoderResult enc.toInvocation out) :
    ∃ next result, Stage c env tick (prior ++ events) next result ∧ AfterEncode c result := by
  have owned : Contained (PointEncode.RISCV64.borrow (encodeBase base) enc.cpu) (scope base c.cpu) :=
    encodeIncluded c.layout.stackFits abi.stack abi.point abi.output
  let atEncode := tick + prior.length
  let localEnv := owned.environment env atEncode
  let callEnv : enc.Environment := ⟨localEnv.schedule, localEnv.event, localEnv.permitted, m,
    c.board.of_system pre.system, pre.state⟩
  obtain ⟨result, ⟨next, ran, state, systems⟩, post, rights⟩ :=
    PointEncode.RISCV64.scheduledReference enc callEnv path value
  have actual : Run env atEncode m enc.cpu events next result := by
    simpa only [Nat.add_zero] using owned.embed env atEncode ran
  exact ⟨next, result, pre.append actual state systems (fun e h a seen => owned.access (rights e h a seen)),
    ⟨post.pc.trans abi.link, post.stack.trans abi.stack⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2600000 in
private theorem pairedEncode {base : Addr} {a b : Call base} (same : SamePublic a b)
    (envA : Environment (scope base a.cpu)) (envB : Environment (scope base b.cpu)) (tick : Nat) :
    ∃ m n u v events, Stage a envA tick events m u ∧ Stage b envB tick events n v ∧
      AfterEncode a u ∧ AfterEncode b v := by
  obtain ⟨m, n, s, t, front, left, right, afterA, afterB⟩ := pairedMultiply same envA envB tick
  obtain ⟨encA, _, startA, abiA⟩ := openForEncode left afterA
  obtain ⟨encB, _, startB, abiB⟩ := openForEncode right afterB
  have sp := afterA.stack.trans ((congrArg (· - 304#64) same.stack).trans afterB.stack.symm)
  have dst := afterA.result.trans (same.output.trans afterB.result.symm)
  have e := observed (code := encodeCode) (flowOutput (afterA.pc.trans afterB.pc.symm) sp dst) (by decide +kernel)
  have startB' := (congrArg (front ++ ·) e).symm ▸ startB
  have pub : PointEncode.RISCV64.SamePublic encA.toInvocation encB.toInvocation :=
    ⟨abiA.stack.trans ((congrArg (· - 304#64) same.stack).trans abiB.stack.symm),
      abiA.point.trans ((congrArg (fun x => x - 304#64 + 64#64) same.stack).trans abiB.point.symm),
      abiA.output.trans (same.output.trans abiB.output.symm), abiA.link.trans abiB.link.symm⟩
  obtain ⟨_, _, tail, pathA, pathB, _, valueA, valueB⟩ := PointEncode.RISCV64.serialPairedResult pub
  obtain ⟨m, u, runA, postA⟩ := executeEncode startA abiA pathA valueA
  obtain ⟨n, v, runB, postB⟩ := executeEncode startB' abiB pathB valueB
  exact ⟨m, n, u, v, _, runA, runB, postA, postB⟩

private theorem executeLeave {base : Addr} {c : Call base}
    {env : Environment (scope base c.cpu)} {tick prior m s}
    (pre : Stage c env tick prior m s) (after : AfterEncode c s) :
    ∃ next out, Stage c env tick (prior ++ observePolyCode returnCode s) next out := by
  have pc : s.pc = base + BitVec.ofNat 64 (byteLength (Part.leading .leave)) := by rw [after.pc]; rfl
  have even : s.pc.toNat % 2 = 0 := by
    rw [after.pc]
    exact forwardEven base 62 (by have := c.layout.baseAligned; omega) (by decide)
  obtain ⟨next, out, path, state, system, owner, _, _, _⟩ :=
    wrapperTrajectory (part := .leave) (pre.ran.text pre.owner c.layout c.wrapper (fun _ h => .inl h))
      pc even (by intro h; contradiction) (fun _ => after.stack) (pre.ran.frameArea c.layout.stack)
      env (tick + prior.length) m (c.board.of_system pre.system) pre.state
  exact ⟨next, out, pre.append path state system owner⟩

theorem physicalPaired {base : Addr} {a b : Call base} (same : SamePublic a b)
    (envA : Environment (scope base a.cpu)) (envB : Environment (scope base b.cpu)) (tick : Nat) :
    ∃ m n u v events, Stage a envA tick events m u ∧ Stage b envB tick events n v := by
  obtain ⟨_, _, s, t, front, left, right, afterA, afterB⟩ := pairedEncode same envA envB tick
  have sp := afterA.stack.trans ((congrArg (· - 304#64) same.stack).trans afterB.stack.symm)
  have e : observePolyCode returnCode s = observePolyCode returnCode t := by
    rw [show returnCode = returnCode.dropLast ++ [scalar .ret 2] by decide +kernel]
    exact scalarReturn_observedPublic (flowSP (afterA.pc.trans afterB.pc.symm) sp) (by decide +kernel)
  obtain ⟨m, u, runA⟩ := executeLeave left afterA
  obtain ⟨n, v, runB⟩ := executeLeave right afterB
  exact ⟨m, n, u, v, _, runA, (congrArg (front ++ ·) e).symm ▸ runB⟩

end Crypto.Ed25519.PublicKey.RISCV64.Qualified

