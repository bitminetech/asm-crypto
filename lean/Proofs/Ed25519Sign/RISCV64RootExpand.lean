import Proofs.Ed25519Sign.RISCV64RootExit
import Proofs.Ed25519Sign.RISCV64Values

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr Access CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.RISCV64 (savedBase)

structure SeedInput (base : Addr) (root : CPU) where
  text : ExpandText base root
  seed : Vector UInt8 32
  readable : ∀ p, (seedRegion root).Contains p → root.mem.canRead p 1 = true
  bytes : ∀ i : Fin 32, root.mem.read8 ((seedRegion root).base + BitVec.ofNat 64 i.val) =
    seed[i.val].toBitVec

set_option maxRecDepth 16000 in
theorem openExpand {base root scope} (entry : Entry base root scope) (input : SeedInput base root)
    (env : Environment scope) (tick : Nat) :
    ∃ (child : Expand.RISCV64.Invocation (expandBase base)) (m : Machine) (before : CPU),
      Progress entry env tick (observePolyCode save root ++ observePolyCode (Segment.call .expand).code before)
        m child.cpu ∧ ExpandABI base root child.cpu ∧ child.machine = m ∧ child.seed = input.seed ∧
      child.cpu.reg 8#5 = root.reg 11#5 ∧ child.cpu.reg 9#5 = root.reg 12#5 ∧
      child.cpu.reg 18#5 = base + 6216#64 ∧ before.pc = base + 48#64 ∧ Saved root child.cpu ∧ PlatformPreserved root child.cpu := by
  obtain ⟨m, s, pre, pc, regs, savedMemory⟩ := saveRun entry env tick
  obtain ⟨next, out, ran, childEntry, platform, callerMemory⟩ := pre.dispatch .expand pc
  have savedSP : s.reg 2#5 = root.reg 2#5 - 592#64 := by simp [CPU.reg, regs, CPU.put]
  have reg (r : Crypto.RISCV64.Reg) (ne : r ≠ 2#5) : s.reg r = root.reg r := by
    rw [show s.reg r = (root.put 2#5 (root.reg 2#5 - 592#64)).reg r from by simp only [CPU.reg, regs]]
    simp [Crypto.RISCV64.reg_put, ne]
    intro zero
    subst r
    exact (Crypto.RISCV64.reg_zero _).symm
  have abi : ExpandABI base root out := by
    have args := childEntry.args
    change (out.reg 10#5, out.reg 11#5, out.reg 12#5, out.reg 13#5) =
      (s.reg 10#5, s.reg 2#5, s.reg 12#5, s.reg 13#5) at args
    exact ⟨childEntry.pc, childEntry.stack.trans savedSP, (congrArg Prod.fst args).trans (reg 10 (by decide)),
      (congrArg (fun x : Addr × Addr × Addr × Addr => x.2.1) args).trans savedSP, childEntry.link⟩
  have layout := entry.layout.expand
  let text := input.text.advance ran.ran ran.owned layout
  have ready (p : Addr) (hit : (seedRegion root).Contains p) : out.mem.canRead p 1 = true :=
    ran.ran.keepsReadable (.inl (layout.seedOwned p hit)) (input.readable p hit)
  have bytes (i : Fin 32) : out.mem.read8 ((seedRegion root).base + BitVec.ofNat 64 i.val) =
      input.seed[i.val].toBitVec := by
    have here := caller_region_contains_offset (seedRegion root) layout.seed.noWrap i.val i.isLt
    exact (sharedByte ran.ran ran.owned layout.separate (layout.seedOwned _ here)).trans (input.bytes i)
  let child := expandCall layout abi next ran.board ran.state text
    (entry.layout.advance ran.ran ran.owned).stack input.seed ready bytes
  have holds := childEntry.holds
  change (out.reg 8#5, out.reg 9#5, out.reg 18#5) = (s.reg 11#5, s.reg 12#5, s.pc + 6168) at holds
  have modulus : out.reg 18#5 = base + 6216#64 := by
    have h := congrArg (fun x : Addr × Addr × Addr => x.2.2) holds
    simpa only [pc, BitVec.add_assoc] using h
  exact ⟨child, next, s, ran, abi, rfl, rfl,
    (congrArg Prod.fst holds).trans (reg 11 (by decide)),
    (congrArg (fun x : Addr × Addr × Addr => x.2.1) holds).trans (reg 12 (by decide)), modulus, pc,
    savedAfterEntry entry.layout (fun p held => (callerMemory p held).trans (savedMemory p held)),
    fun r h => (platform r h).trans (reg r (by rcases h with rfl | rfl <;> decide))⟩

structure ExpandedSeed (base : Addr) (root out : CPU) (seed : Vector UInt8 32) : Prop where
  cursor : Cursor base root out 68
  saved : Saved root out
  scalar : ∀ i : Fin 32, out.mem.read8 (root.reg 2#5 - 592#64 + BitVec.ofNat 64 i.val) =
    (Crypto.Reference.Ed25519ExpandRFC.reference seed).1[i.val].toBitVec
  noncePrefix : ∀ i : Fin 32, out.mem.read8 (root.reg 2#5 - 592#64 + BitVec.ofNat 64 (32 + i.val)) =
    (Crypto.Reference.Ed25519ExpandRFC.reference seed).2[i.val].toBitVec

private theorem expandedSeed {base root out seed} {child : Expand.RISCV64.Invocation (expandBase base)}
    (abi : ExpandABI base root child.cpu) (value : Expand.RISCV64.NativeResult child out) (saved : Saved root out)
    (key : child.seed = seed) (msg : child.cpu.reg 8#5 = root.reg 11#5)
    (sig : child.cpu.reg 9#5 = root.reg 12#5) (modulus : child.cpu.reg 18#5 = base + 6216#64) :
    ExpandedSeed base root out seed := by
  refine ⟨⟨value.abi.returns.trans abi.link, value.abi.stack.trans abi.stack, ?_, ?_, ?_⟩, saved, ?_, ?_⟩
  · exact (show out.reg 8#5 = child.cpu.reg 8#5 from value.abi.saved ⟨1, by decide⟩).trans msg
  · exact (show out.reg 9#5 = child.cpu.reg 9#5 from value.abi.saved ⟨2, by decide⟩).trans sig
  · exact (show out.reg 18#5 = child.cpu.reg 18#5 from value.abi.saved ⟨3, by decide⟩).trans modulus
  · intro i
    simpa only [abi.result, key] using value.scalar i
  · intro i
    simpa only [abi.result, key] using value.noncePrefix i

theorem pairedExpand {base rootA rootB scopeA scopeB}
    (a : Entry base rootA scopeA) (b : Entry base rootB scopeB)
    (seedA : SeedInput base rootA) (seedB : SeedInput base rootB)
    (stack : rootA.reg 2#5 = rootB.reg 2#5) (seedAddr : rootA.reg 10#5 = rootB.reg 10#5)
    (envA : Environment scopeA) (envB : Environment scopeB) (tick : Nat) :
    ∃ events m n u v, Progress a envA tick events m u ∧ Progress b envB tick events n v ∧
      ExpandedSeed base rootA u seedA.seed ∧ ExpandedSeed base rootB v seedB.seed ∧ StageFacts rootA rootB u v events.length 45300 := by
  obtain ⟨callA, _, beforeA, pathA, abiA, machineA, keyA, msgA, sigA, modA, pcA, saveA, inPlatA⟩ :=
    openExpand a seedA envA tick
  obtain ⟨callB, _, beforeB, pathB, abiB, machineB, keyB, msgB, sigB, modB, pcB, saveB, inPlatB⟩ :=
    openExpand b seedB envB tick
  let front := observePolyCode save rootA ++ observePolyCode (Segment.call .expand).code beforeA
  have same : front = observePolyCode save rootB ++ observePolyCode (Segment.call .expand).code beforeB :=
    congrArg₂ (· ++ ·) (saveTrace (a.pc.trans b.pc.symm) stack) (dispatchTrace .expand (pcA.trans pcB.symm))
  have pathB' := same.symm ▸ pathB
  obtain ⟨events, m, n, u, v, bound, ranA, ranB, stateA, stateB, sysA, sysB,
      valueA, valueB, ownsA, ownsB, localA, localB⟩ :=
    Expansion.paired a.layout.expand b.layout.expand abiA abiB callA callB rfl rfl stack seedAddr
      envA envB (tick + front.length)
  have saved {root scope} {env : Environment scope} {child : Expand.RISCV64.Invocation (expandBase base)}
      {next out} (layout : RootLayout base root scope) (abi : ExpandABI base root child.cpu)
      (old : Saved root child.cpu) (ran : Crypto.Ed25519.PublicKey.RISCV64.Qualified.Run
        env (tick + front.length) child.machine child.cpu events next out)
      (owned : Owned child.memory.scope events) : Saved root out := by
    have fr : child.memory.frame = regionSlice (rootFrame root) 0 1360 := by
      change Crypto.HMACSHA256.stackRegion (child.cpu.reg 2#5) 1360 =
        regionSlice (Crypto.HMACSHA256.stackRegion (root.reg 2#5) 1952) 0 1360
      rw [abi.stack, stackRegion_slice _ _ _ _ (by decide)]
      unfold Crypto.HMACSHA256.stackRegion
      rw [BitVec.sub_sub]
      rfl
    have dst : child.memory.output = regionSlice (rootFrame root) 1360 64 := by
      change (⟨child.cpu.reg 11#5, 64⟩ : Region) =
        regionSlice (Crypto.HMACSHA256.stackRegion (root.reg 2#5) 1952) 1360 64
      rw [abi.result, stackRegion_slice _ _ _ _ (by decide)]
    intro i
    refine (readSaved layout child.cpu out (fun p hit => workByte_kept ran owned
      (.inr (layout.expand.inside (by decide : 1840 + 104 ≤ 1952) hit)) ?_) i).trans (old i)
    rintro (output | stackFrame)
    · exact FrameBytes.apart layout 1840 104 1360 64 (by decide) (by decide) (by decide) hit (dst ▸ output)
    · exact FrameBytes.apart layout 1840 104 0 1360 (by decide) (by decide) (by decide) hit (fr ▸ stackFrame)
  have elapsed : front.length ≤ 68 := by
    unfold front
    rw [List.length_append, observePolyCode_length, observePolyCode_length]
    decide +kernel
  exact ⟨front ++ events, m, n, u, v, pathA.append (machineA ▸ ranA) stateA (machineA ▸ sysA) ownsA,
    pathB'.append (machineB ▸ ranB) stateB (machineB ▸ sysB) ownsB,
    expandedSeed abiA valueA (saved a.layout abiA saveA ranA localA) keyA msgA sigA modA,
    expandedSeed abiB valueB (saved b.layout abiB saveB ranB localB) keyB msgB sigB modB,
    ⟨by rw [List.length_append]; omega, inPlatA.trans valueA.platform, inPlatB.trans valueB.platform⟩⟩

#print axioms openExpand
#print axioms pairedExpand

end Crypto.Ed25519.Sign.RISCV64
