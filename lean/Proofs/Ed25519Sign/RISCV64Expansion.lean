import Proofs.Ed25519Sign.RISCV64Trajectory
import Proofs.Ed25519PublicKey.RISCV64QualifiedMemory
import Proofs.Ed25519Expand.RISCV64Equal
import Proofs.Poly1305.RISCV64Init

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)
open Crypto.Keccak256 (byteLength)
open private stageCall from Proofs.Ed25519Sign.RISCV64Stages
open Crypto.RISCV64.SailPort (Machine RAMWindow ScalarBoard StateAgrees)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_slice)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.SHA512OneShot (memoryView PermissionView)
open Crypto.ARM64.Imported (allPerm_true_iff address_reconstruct)
open FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained Environment Run)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)

abbrev expandBase (base : Addr) := base + 784#64
abbrev expandText (base : Addr) : Region := ⟨expandBase base, 138⟩
abbrev hashClosure (base : Addr) : Region := ⟨Expand.RISCV64.shaBase (expandBase base), 3032⟩
abbrev rootFrame (s : CPU) : Region := ⟨frameBase s, 1952⟩
abbrev seedRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩

structure ExpandLayout (base : Addr) (root : CPU) (scope : BorrowScope) : Prop where
  stack : RAMWindow (frameBase root) 1952
  stackFits : 1952 ≤ (root.reg 2#5).toNat
  stackAligned : (root.reg 2#5).toNat % 16 = 0
  seed : RAMWindow (root.reg 10#5) 32
  seedAligned : (root.reg 10#5).toNat % 8 = 0
  baseAligned : base.toNat % 8 = 0
  stackOwned : ∀ p, (rootFrame root).Contains p → scope.exclusive p
  seedOwned : ∀ p, (seedRegion root).Contains p → scope.shared p
  textOwned : ∀ p, (expandText base).Contains p → scope.shared p
  shaOwned : ∀ p, (hashClosure base).Contains p → scope.shared p
  separate : ∀ p, scope.shared p → scope.exclusive p → False

theorem ExpandLayout.inside {base root scope} (c : ExpandLayout base root scope)
    {offset count p} (fits : offset + count ≤ 1952)
    (hit : (regionSlice (rootFrame root) offset count).Contains p) : scope.exclusive p :=
  c.stackOwned p (Crypto.HMACSHA256.regionSlice_inside (rootFrame root) _ _ c.stack.noWrap fits p hit)

structure ExpandABI (base : Addr) (root entered : CPU) : Prop where
  pc : entered.pc = expandBase base
  stack : entered.reg 2#5 = root.reg 2#5 - 592#64
  seed : entered.reg 10#5 = root.reg 10#5
  result : entered.reg 11#5 = root.reg 2#5 - 592#64
  link : entered.reg 1#5 = base + 68#64

abbrev expandMemory (base : Addr) (s : CPU) := Expand.RISCV64.memory (expandBase base) s
abbrev expandView (base : Addr) (s : CPU) : CPU :=
  {s with mem := memoryView (expandMemory base s).policy s.mem}

theorem expandDispatch (base : Addr) (root before entered : CPU)
    (pc : before.pc = base + 48#64)
    (sp : before.reg 2#5 = root.reg 2#5 - 592#64)
    (seed : before.reg 10#5 = root.reg 10#5)
    (outPC : entered.pc = (execute (Segment.call .expand).code before).pc)
    (outRegs : entered.regs = (execute (Segment.call .expand).code before).regs) :
    ExpandABI base root entered := by
  have reg (r : Crypto.RISCV64.Reg) :
      entered.reg r = (execute (Segment.call .expand).code before).reg r := by
    simp only [CPU.reg, outRegs]
  obtain ⟨args, stack, _, cursor⟩ := stage_arguments .expand before
  have first := congrArg Prod.fst args
  have second := congrArg (fun v => v.2.1) args
  simp only [arguments, stageArguments] at first second
  let ready := execute (stageSetup .expand) before
  have atCall : ready.pc = base + 64#64 := by
    rw [show ready.pc = _ from cursor, pc, BitVec.add_assoc]
    rfl
  have trajectory : execute (Segment.call .expand).code before = (stageCall .expand).step ready := by
    rw [show (Segment.call .expand).code = stageSetup .expand ++ [stageCall .expand] from rfl,
      Crypto.Poly1305.RISCV64.execute_append]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [outPC, trajectory]
    simp (config := {decide := true}) [stageCall, stageSite, stageStart, stageLength, stageTarget,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.put, atCall, BitVec.add_assoc]
  · rw [reg, trajectory]
    simpa (config := {decide := true}) [stageCall, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.put, CPU.reg]
      using (show ready.reg 2#5 = _ from stack.trans sp)
  · rw [reg, trajectory]
    simpa (config := {decide := true}) [stageCall, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.put, CPU.reg]
      using (show ready.reg 10#5 = _ from first.trans seed)
  · rw [reg, trajectory]
    simpa (config := {decide := true}) [stageCall, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.put, CPU.reg]
      using (show ready.reg 11#5 = _ from second.trans sp)
  · rw [reg, trajectory]
    simp (config := {decide := true}) [stageCall, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.put, CPU.reg, atCall, BitVec.add_assoc]

private theorem ByteArea.readAt {s : CPU} {p start : Addr} {n : Nat}
    (area : ByteArea s start n) (hit : (⟨start, n⟩ : Region).Contains p) : s.mem.canRead p 1 = true := by
  have lower : start.toNat ≤ p.toNat := hit.1
  have bound : p.toNat < start.toNat + n := hit.2
  have small : (p - start).toNat < n := by rw [BitVec.toNat_sub_of_le lower]; omega
  exact (congrArg (fun q => s.mem.canRead q 1) (address_reconstruct start p)).symm.trans (area.read _ small)

private theorem ByteArea.writeAt {s : CPU} {p start : Addr} {n : Nat}
    (area : ByteArea s start n) (hit : (⟨start, n⟩ : Region).Contains p) : s.mem.canWrite p 1 = true := by
  have lower : start.toNat ≤ p.toNat := hit.1
  have bound : p.toNat < start.toNat + n := hit.2
  have small : (p - start).toNat < n := by rw [BitVec.toNat_sub_of_le lower]; omega
  exact (congrArg (fun q => s.mem.canWrite q 1) (address_reconstruct start p)).symm.trans (area.write _ small)

structure ExpandText (base : Addr) (s : CPU) where
  wrapper : CallerText Expand.RISCV64.expandImage (expandBase base) 138 (expandView base s)
  sha : Crypto.SHA512Blocks.RISCV64.Caller.LinkedImage (hashClosure base).base (expandView base s)
  shaRAM : RAMWindow (hashClosure base).base 3032
  readText : ∀ p, (expandText base).Contains p → s.mem.canRead p 1 = true
  executeText : ∀ p, (expandText base).Contains p → s.mem.canExec p 1 = true
  readSHA : ∀ p, (hashClosure base).Contains p → s.mem.canRead p 1 = true
  executeSHA : ∀ p, (hashClosure base).Contains p → s.mem.canExec p 1 = true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def expandCall {base root entered scope} (layout : ExpandLayout base root scope) (args : ExpandABI base root entered)
    (machine : Machine) (board : ScalarBoard machine)
    (agrees : StateAgrees machine entered)
    (image : ExpandText base entered)
    (frame : ByteArea entered (rootFrame root).base 1952)
    (seed : Vector UInt8 32)
    (seedRead : ∀ p, (seedRegion root).Contains p → entered.mem.canRead p 1 = true)
    (seedBytes : ∀ i : Fin 32, entered.mem.read8 ((seedRegion root).base + BitVec.ofNat 64 i.val) =
      seed[i.val].toBitVec) : Expand.RISCV64.Invocation (expandBase base) := by
  let m := expandMemory base entered
  have src : m.seed = seedRegion root := by
    change (⟨entered.reg 10#5, 32⟩ : Region) = _
    rw [args.seed]
  have fr : m.frame = regionSlice (rootFrame root) 0 1360 := by
    change Crypto.HMACSHA256.stackRegion (entered.reg 2#5) 1360 = _
    change Crypto.HMACSHA256.stackRegion (entered.reg 2#5) 1360 =
      regionSlice (Crypto.HMACSHA256.stackRegion (root.reg 2#5) 1952) 0 1360
    rw [args.stack, stackRegion_slice _ _ _ _ (by decide)]
    unfold Crypto.HMACSHA256.stackRegion
    rw [BitVec.sub_sub]
    rfl
  have dst : m.output = regionSlice (rootFrame root) 1360 64 := by
    change (⟨entered.reg 11#5, 64⟩ : Region) = _
    change (⟨entered.reg 11#5, 64⟩ : Region) =
      regionSlice (Crypto.HMACSHA256.stackRegion (root.reg 2#5) 1952) 1360 64
    rw [args.result, stackRegion_slice _ _ _ _ (by decide)]
  have frameAccess : ByteArea entered m.frame.base 1360 := by
    rw [fr]
    exact frame.slice 0 1360 (by decide) (by decide) (by decide)
  have outputAccess : ByteArea entered m.output.base 64 := by
    rw [dst]
    exact frame.slice 1360 64 (by decide) (by decide) (by decide)
  have noShared (p : Addr) (share : m.scope.shared p) (write : m.scope.exclusive p) : False := by
    apply layout.separate p
    · rcases share with a | b | c
      · exact layout.seedOwned p (src ▸ a)
      · exact layout.textOwned p b
      · exact layout.shaOwned p c
    · rcases write with a | b
      · exact layout.inside (by decide : 1360 + 64 ≤ 1952) (dst ▸ a)
      · exact layout.inside (by decide : 0 + 1360 ≤ 1952) (fr ▸ b)
  have localLayout : m.Layout := by
    refine ⟨src ▸ layout.seed.noWrap, outputAccess.ram.noWrap, frameAccess.ram.noWrap, image.wrapper.ram.noWrap,
      image.shaRAM.noWrap, fun _ h => h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun p h => noShared p (.inl h.1) (.inl h.2)
    · exact fun p h => noShared p (.inl h.1) (.inr h.2)
    · intro p h
      rw [dst, fr] at h
      exact regionSlices_disjoint (rootFrame root) 0 1360 1360 64 layout.stack.noWrap (by decide)
        (by change _ ≤ 1952; decide) p ⟨h.2, h.1⟩
    · exact fun p h => noShared p (.inr (.inl h.2)) (.inl h.1)
    · exact fun p h => noShared p (.inr (.inr h.2)) (.inl h.1)
    · exact fun p h => noShared p (.inr (.inl h.2)) (.inr h.1)
    · exact fun p h => noShared p (.inr (.inr h.2)) (.inr h.1)
  have readable (p : Addr) (h : m.scope.protected p) : entered.mem.canRead p 1 = true := by
    rcases h with (a | b | c) | (d | e)
    · exact seedRead p (src ▸ a)
    · exact image.readText p b
    · exact image.readSHA p c
    · exact ByteArea.readAt outputAccess d
    · exact ByteArea.readAt frameAccess e
  have writable (p : Addr) (h : m.scope.exclusive p) : entered.mem.canWrite p 1 = true :=
    h.elim (ByteArea.writeAt outputAccess) (ByteArea.writeAt frameAccess)
  have rights := m.scoped localLayout entered.mem
  have permits : PermissionView m.policy entered.mem := by
    refine ⟨fun p h => readable p (rights.read p ?_), fun p h => writable p (rights.write p ?_), ?_⟩
    · simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h
      have bit := (allPerm_true_iff _ (·.r) p 1).mp h.1 0 (by decide)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using bit
    · simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm] using h
    · intro p h
      have ex : ((memoryView m.policy entered.mem).perm p).x = true := by
        simpa [Arm64.Memory.canExec, Arm64.Memory.allPerm] using h
      by_cases text : m.text.Contains p
      · exact image.executeText p text
      · by_cases sha : m.shaText.Contains p
        · exact image.executeSHA p sha
        · rw [m.viewPerm] at ex
          unfold Expand.Memory.policy at ex
          rw [if_neg (not_or.mpr ⟨text, sha⟩)] at ex
          split at ex
          · contradiction
          split at ex
          · contradiction
          split at ex <;> contradiction
  have sp : (entered.reg 2#5).toNat = (root.reg 2#5).toNat - 592 := by
    rw [args.stack, BitVec.toNat_sub_of_le (Nat.le_trans (by decide : (592#64 : Addr).toNat ≤ 1952) layout.stackFits)]
    rfl
  refine ⟨entered, seed, machine, board, agrees, args.pc, aligned_add _ _ layout.baseAligned (by decide),
    ?_, by rw [sp]; have := layout.stackAligned; have := layout.stackFits; omega, ?_, ?_,
    by rw [sp]; have := layout.stackFits; omega,
    frameAccess.ram, args.seed ▸ layout.seed, outputAccess.ram, image.shaRAM, localLayout, permits, ?_,
    image.wrapper, image.sha⟩
  · rw [args.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    have := layout.baseAligned
    change (base.toNat + 68) % 2 = 0
    omega
  · rw [args.seed]
    exact layout.seedAligned
  · rw [args.result, ← args.stack, sp]
    have := layout.stackAligned
    have := layout.stackFits
    omega
  · intro i
    rw [args.seed]
    exact seedBytes i


namespace Expansion

def localEnvironment {base} (call : Expand.RISCV64.Invocation base)
    {parent : BorrowScope} (inside : Contained call.memory.scope parent)
    (env : Environment parent) (tick : Nat) : call.Env :=
  let localEnv := inside.environment env tick
  ⟨localEnv.schedule, localEnv.event, localEnv.permitted⟩

theorem paired {base rootA rootB enteredA enteredB scopeA scopeB}
    (layoutA : ExpandLayout base rootA scopeA) (layoutB : ExpandLayout base rootB scopeB)
    (argsA : ExpandABI base rootA enteredA) (argsB : ExpandABI base rootB enteredB)
    (a b : Expand.RISCV64.Invocation (expandBase base))
    (startA : a.cpu = enteredA) (startB : b.cpu = enteredB)
    (stack : rootA.reg 2#5 = rootB.reg 2#5) (seed : rootA.reg 10#5 = rootB.reg 10#5)
    (envA : Environment scopeA) (envB : Environment scopeB) (tick : Nat) :
    ∃ events nextA nextB outA outB, events.length ≤ 45232 ∧
      Run envA tick a.machine a.cpu events nextA outA ∧
      Run envB tick b.machine b.cpu events nextB outB ∧
      StateAgrees nextA outA ∧ StateAgrees nextB outB ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree a.machine nextA ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree b.machine nextB ∧
      Expand.RISCV64.NativeResult a outA ∧ Expand.RISCV64.NativeResult b outB ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess scopeA (Crypto.RISCV64.memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess scopeB (Crypto.RISCV64.memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess a.memory.scope (Crypto.RISCV64.memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess b.memory.scope (Crypto.RISCV64.memoryEvent access)) := by
  have inside {root entered scope} (layout : ExpandLayout base root scope) (args : ExpandABI base root entered) :
      Contained (expandMemory base entered).scope scope := by
    have src : (expandMemory base entered).seed = seedRegion root := by
      change (⟨entered.reg 10#5, 32⟩ : Region) = _
      rw [args.seed]
    have fr : (expandMemory base entered).frame = regionSlice (rootFrame root) 0 1360 := by
      change Crypto.HMACSHA256.stackRegion (entered.reg 2#5) 1360 =
        regionSlice (Crypto.HMACSHA256.stackRegion (root.reg 2#5) 1952) 0 1360
      rw [args.stack, stackRegion_slice _ _ _ _ (by decide)]
      unfold Crypto.HMACSHA256.stackRegion
      rw [BitVec.sub_sub]
      rfl
    have dst : (expandMemory base entered).output = regionSlice (rootFrame root) 1360 64 := by
      change (⟨entered.reg 11#5, 64⟩ : Region) =
        regionSlice (Crypto.HMACSHA256.stackRegion (root.reg 2#5) 1952) 1360 64
      rw [args.result, stackRegion_slice _ _ _ _ (by decide)]
    have exclusive (p : Addr) (h : (expandMemory base entered).scope.exclusive p) :
        scope.exclusive p := by
      rcases h with h | h
      · exact layout.inside (by decide : 1360 + 64 ≤ 1952) (dst ▸ h)
      · exact layout.inside (by decide : 0 + 1360 ≤ 1952) (fr ▸ h)
    refine ⟨?_, exclusive⟩
    intro p h
    rcases h with (h | h | h) | h
    · exact .inl (layout.seedOwned p (src ▸ h))
    · exact .inl (layout.textOwned p h)
    · exact .inl (layout.shaOwned p h)
    · exact .inr (exclusive p h)
  have insideA : Contained a.memory.scope scopeA := by
    change Contained (expandMemory base a.cpu).scope scopeA
    rw [startA]
    exact inside layoutA argsA
  have insideB : Contained b.memory.scope scopeB := by
    change Contained (expandMemory base b.cpu).scope scopeB
    rw [startB]
    exact inside layoutB argsB
  have same : a.PubliclyAgrees b := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [startA, startB, argsA.pc, argsB.pc]
    · intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h | h | h <;> subst r
      · rfl
      · change a.cpu.reg 2#5 = b.cpu.reg 2#5
        rw [startA, startB, argsA.stack, argsB.stack, stack]
      · change a.cpu.reg 10#5 = b.cpu.reg 10#5
        rw [startA, startB, argsA.seed, argsB.seed, seed]
      · change a.cpu.reg 11#5 = b.cpu.reg 11#5
        rw [startA, startB, argsA.result, argsB.result, stack]
    · rw [startA, startB, argsA.link, argsB.link]
  obtain ⟨events, _, _, pathA, pathB, resultA, resultB, bound⟩ := Expand.RISCV64.paired same
  obtain ⟨outA, ⟨nextA, ranA, stateA, sysA⟩, nativeA⟩ :=
    Expand.RISCV64.lift_native a (localEnvironment a insideA envA tick) pathA resultA
  obtain ⟨outB, ⟨nextB, ranB, stateB, sysB⟩, nativeB⟩ :=
    Expand.RISCV64.lift_native b (localEnvironment b insideB envB tick) pathB resultB
  exact ⟨events, nextA, nextB, outA, outB, bound,
    by simpa only [Nat.add_zero] using insideA.embed envA tick ranA,
    by simpa only [Nat.add_zero] using insideB.embed envB tick ranB,
    stateA, stateB, sysA, sysB, nativeA, nativeB,
    fun e seen access found => insideA.access (pathA.accesses (a.scoped a.cpu.mem) e seen access found),
    fun e seen access found => insideB.access (pathB.accesses (b.scoped b.cpu.mem) e seen access found),
    pathA.accesses (a.scoped a.cpu.mem), pathB.accesses (b.scoped b.cpu.mem)⟩

#print axioms paired

end Expansion

#print axioms expandCall

end Crypto.Ed25519.Sign.RISCV64
