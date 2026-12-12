import Proofs.Ed25519PublicKey.RISCV64QualifiedMemory
import Proofs.Ed25519Expand.RISCV64Equal

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (Machine RAMWindow ScalarBoard StateAgrees)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_slice)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.SHA512OneShot (memoryView PermissionView)
open Crypto.ARM64.Imported (allPerm_true_iff address_reconstruct)
open FePow.RISCV64 (ByteArea)

structure ExpandABI (base : Addr) (root entered : CPU) : Prop where
  pc : entered.pc = expandBase base
  stack : entered.reg 2#5 = root.reg 2#5 - 304#64
  seed : entered.reg 10#5 = root.reg 10#5
  result : entered.reg 11#5 = root.reg 2#5 - 304#64
  link : entered.reg 1#5 = base + 38#64

abbrev expandMemory (base : Addr) (s : CPU) := Expand.RISCV64.memory (expandBase base) s
abbrev expandView (base : Addr) (s : CPU) : CPU :=
  {s with mem := memoryView (expandMemory base s).policy s.mem}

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
def expandCall {base root entered} (layout : Layout base root) (args : ExpandABI base root entered)
    (machine : Machine) (board : ScalarBoard machine)
    (agrees : StateAgrees machine entered)
    (image : ExpandText base entered)
    (frame : ByteArea entered (rootFrame root).base 1664)
    (seed : Vector UInt8 32)
    (seedRead : ∀ p, (seedRegion root).Contains p → entered.mem.canRead p 1 = true)
    (seedBytes : ∀ i : Fin 32, entered.mem.read8 ((seedRegion root).base + BitVec.ofNat 64 i.val) =
      seed[i.val].toBitVec) : Expand.RISCV64.Invocation (expandBase base) := by
  let m := expandMemory base entered
  have src : m.seed = seedRegion root := by
    change (⟨entered.reg 10#5, 32⟩ : Region) = _
    rw [args.seed]
    rfl
  have fr : m.frame = regionSlice (rootFrame root) 0 1360 := by
    change Crypto.HMACSHA256.stackRegion (entered.reg 2#5) 1360 = _
    rw [args.stack, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    unfold Crypto.HMACSHA256.stackRegion
    rw [BitVec.sub_sub]
    rfl
  have dst : m.output = regionSlice (rootFrame root) 1360 64 := by
    change (⟨entered.reg 11#5, 64⟩ : Region) = _
    rw [args.result, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have frameAccess : ByteArea entered m.frame.base 1360 := by
    rw [fr]
    exact frame.slice 0 1360 (by decide) (by decide) (by decide)
  have outputAccess : ByteArea entered m.output.base 64 := by
    rw [dst]
    exact frame.slice 1360 64 (by decide) (by decide) (by decide)
  have noShared (p : Addr) (share : m.scope.shared p) (write : m.scope.exclusive p) : False := by
    apply layout.sharedSeparate p
    · rcases share with a | b | c
      · exact .inr (.inl (src ▸ a))
      · exact .inr (.inr (.inr (.inl b)))
      · exact .inr (.inr (.inr (.inr (.inl c))))
    · apply Or.inl
      rcases write with a | b
      · exact layout.inside (by decide : 1360 + 64 ≤ 1664) (dst ▸ a)
      · exact layout.inside (by decide : 0 + 1360 ≤ 1664) (fr ▸ b)
  have localLayout : m.Layout := by
    refine ⟨src ▸ layout.seed.noWrap, outputAccess.ram.noWrap, frameAccess.ram.noWrap, image.wrapper.ram.noWrap,
      image.shaRAM.noWrap, fun _ h => h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun p h => noShared p (.inl h.1) (.inl h.2)
    · exact fun p h => noShared p (.inl h.1) (.inr h.2)
    · intro p h
      rw [dst, fr] at h
      exact regionSlices_disjoint _ 0 1360 1360 64 layout.stack.ram.noWrap (by decide)
        (by change _ ≤ 1664; decide) p ⟨h.2, h.1⟩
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
  have sp : (entered.reg 2#5).toNat = (root.reg 2#5).toNat - 304 := by
    rw [args.stack, BitVec.toNat_sub_of_le (Nat.le_trans (by decide : (304#64 : Addr).toNat ≤ 1664) layout.stackFits)]
    rfl
  refine ⟨entered, seed, machine, board, agrees, args.pc, aligned_add _ _ layout.baseAligned (by decide),
    ?_, by rw [sp]; have := layout.stackAligned; have := layout.stackFits; omega, ?_, ?_,
    by rw [sp]; have := layout.stackFits; omega,
    frameAccess.ram, args.seed ▸ layout.seed, outputAccess.ram, image.shaRAM, localLayout, permits, ?_,
    image.wrapper, image.sha⟩
  · rw [args.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    have := layout.baseAligned
    change (base.toNat + 38) % 2 = 0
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

def Contained.expandEnvironment {base} (call : Expand.RISCV64.Invocation base)
    {parent : BorrowScope} (inside : Contained call.memory.scope parent)
    (env : Environment parent) (tick : Nat) : call.Env :=
  let localEnv := inside.environment env tick
  ⟨localEnv.schedule, localEnv.event, localEnv.permitted⟩

theorem expandPaired {base rootA rootB enteredA enteredB}
    (layoutA : Layout base rootA) (layoutB : Layout base rootB)
    (argsA : ExpandABI base rootA enteredA) (argsB : ExpandABI base rootB enteredB)
    (a b : Expand.RISCV64.Invocation (expandBase base))
    (startA : a.cpu = enteredA) (startB : b.cpu = enteredB)
    (stack : rootA.reg 2#5 = rootB.reg 2#5) (seed : rootA.reg 10#5 = rootB.reg 10#5)
    (envA : Environment (scope base rootA)) (envB : Environment (scope base rootB)) (tick : Nat) :
    ∃ events nextA nextB outA outB, events.length ≤ 45232 ∧
      Run envA tick a.machine a.cpu events nextA outA ∧
      Run envB tick b.machine b.cpu events nextB outB ∧
      StateAgrees nextA outA ∧ StateAgrees nextB outB ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree a.machine nextA ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree b.machine nextB ∧
      Expand.RISCV64.NativeResult a outA ∧ Expand.RISCV64.NativeResult b outB ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (scope base rootA) (Crypto.RISCV64.memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (scope base rootB) (Crypto.RISCV64.memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess a.memory.scope (Crypto.RISCV64.memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess b.memory.scope (Crypto.RISCV64.memoryEvent access)) := by
  have insideA : Contained a.memory.scope (scope base rootA) := by
    change Contained (expandMemory base a.cpu).scope _
    rw [startA]
    exact expandIncluded layoutA.stackFits argsA.stack argsA.seed argsA.result
  have insideB : Contained b.memory.scope (scope base rootB) := by
    change Contained (expandMemory base b.cpu).scope _
    rw [startB]
    exact expandIncluded layoutB.stackFits argsB.stack argsB.seed argsB.result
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
    Expand.RISCV64.lift_native a (insideA.expandEnvironment a envA tick) pathA resultA
  obtain ⟨outB, ⟨nextB, ranB, stateB, sysB⟩, nativeB⟩ :=
    Expand.RISCV64.lift_native b (insideB.expandEnvironment b envB tick) pathB resultB
  exact ⟨events, nextA, nextB, outA, outB, bound,
    by simpa only [Nat.add_zero] using insideA.embed envA tick ranA,
    by simpa only [Nat.add_zero] using insideB.embed envB tick ranB,
    stateA, stateB, sysA, sysB, nativeA, nativeB,
    fun e seen access found => insideA.access (pathA.accesses (a.scoped a.cpu.mem) e seen access found),
    fun e seen access found => insideB.access (pathB.accesses (b.scoped b.cpu.mem) e seen access found),
    pathA.accesses (a.scoped a.cpu.mem), pathB.accesses (b.scoped b.cpu.mem)⟩

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
