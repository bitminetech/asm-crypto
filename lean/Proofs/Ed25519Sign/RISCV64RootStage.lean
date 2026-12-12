import Proofs.Ed25519Sign.RISCV64Resources
import Proofs.Ed25519Sign.RISCV64Frame
import Proofs.Ed25519PublicKey.RISCV64QualifiedBoundaries

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr Access CPU)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Poly1305.RISCV64 (execute savedBase)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Run Environment observed)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def PlatformPreserved (before out : CPU) : Prop :=
  ∀ r : Crypto.RISCV64.Reg, r = 3#5 ∨ r = 4#5 → out.reg r = before.reg r

theorem PlatformPreserved.trans {a b c : CPU} (ab : PlatformPreserved a b) (bc : PlatformPreserved b c) :
    PlatformPreserved a c := fun r h => (bc r h).trans (ab r h)

structure StageFacts (s t outA outB : CPU) (steps limit : Nat) : Prop where
  bound : steps ≤ limit
  platformA : PlatformPreserved s outA
  platformB : PlatformPreserved t outB

theorem StageFacts.append {s t u v outA outB : CPU} {front back first second : Nat}
    (a : StageFacts s t u v front first) (b : StageFacts u v outA outB back second) :
    StageFacts s t outA outB (front + back) (first + second) :=
  ⟨Nat.add_le_add a.bound b.bound, a.platformA.trans b.platformA, a.platformB.trans b.platformB⟩

theorem StageFacts.weaken {s t u v : CPU} {steps a b : Nat}
    (facts : StageFacts s t u v steps a) (ordered : a ≤ b) : StageFacts s t u v steps b :=
  ⟨facts.bound.trans ordered, facts.platformA, facts.platformB⟩

structure Entry (base : Addr) (root : CPU) (scope : BorrowScope) where
  layout : RootLayout base root scope
  pc : root.pc = base
  machine : Machine
  board : ScalarBoard machine
  state : StateAgrees machine root

structure Progress {base root scope} (entry : Entry base root scope)
    (env : Environment scope) (tick : Nat) (events : List (List Access)) (m : Machine) (s : CPU) : Prop where
  ran : Run env tick entry.machine root events m s
  state : StateAgrees m s
  system : SystemRegistersAgree entry.machine m
  owned : Owned scope events

theorem Progress.append {base root scope} {entry : Entry base root scope} {env tick events m s}
    (head : Progress entry env tick events m s) {tail next result}
    (path : Run env (tick + events.length) m s tail next result)
    (state : StateAgrees next result) (system : SystemRegistersAgree m next) (owned : Owned scope tail) :
    Progress entry env tick (events ++ tail) next result :=
  ⟨head.ran.append path, state, head.system.trans system, head.owned.append owned⟩

theorem Progress.board {base root scope} {entry : Entry base root scope} {env tick events m s}
    (p : Progress entry env tick events m s) : ScalarBoard m :=
  entry.board.of_system p.system

def Saved (root s : CPU) : Prop :=
  ∀ i : Fin 13, s.mem.read64 (savedBase root + BitVec.ofNat 64 (8 * i.val)) =
    root.reg (frameSlot i.val).register

theorem stackFlow {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    PublicFlow [0, 2] s t := by
  refine ⟨pc, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact sp

theorem saveTrace {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observePolyCode save s = observePolyCode save t :=
  observed (stackFlow pc sp) (by decide +kernel)

theorem saveRun {base root scope} (entry : Entry base root scope) (env : Environment scope)
    (tick : Nat) :
    ∃ m s, Progress entry env tick (observePolyCode save root) m s ∧
      s.pc = base + 48#64 ∧ s.regs = (root.put 2#5 (root.reg 2#5 - 592#64)).regs ∧
      (∀ p, scope.protected p → s.mem.read8 p = (entered root).mem.read8 p) := by
  have pc : root.pc = base + BitVec.ofNat 64 (Crypto.Keccak256.byteLength Segment.save.leading) := by
    rw [show Crypto.Keccak256.byteLength Segment.save.leading = 0 from rfl]
    simpa using entry.pc
  have even : root.pc.toNat % 2 = 0 :=
    stageEven entry.layout.expand.baseAligned pc (by decide)
  obtain ⟨next, out, actual, state, system, owned, finalPC, registers, memory⟩ :=
    trajectory (seg := .save) entry.layout.wrapper pc even (fun _ => rfl)
      (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
      env tick entry.machine entry.board entry.state
  exact ⟨next, out, ⟨actual, state, system, owned⟩,
    finalPC.trans ((entered_pc root).trans (congrArg (· + 48#64) entry.pc)),
    registers.trans (entered_effect root).1, memory⟩

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.SHA512OneShot (memoryView)


theorem sharedByte {scope} {env : Environment scope} {tick m s events next out p}
    (ran : Run env tick m s events next out) (owner : Owned scope events)
    (apart : ∀ p, scope.shared p → ¬scope.exclusive p) (held : scope.shared p) :
    out.mem.read8 p = s.mem.read8 p :=
  read8_of_cell p (ran.keepsShared owner apart held)


def ExpandText.advance {base root scope : _} {env : Environment scope} {tick m s events next out}
    (image : ExpandText base s)
    (ran : Run env tick m s events next out) (owner : Owned scope events)
    (layout : ExpandLayout base root scope) : ExpandText base out := by
  have text (p : Addr) (h : (expandText base).Contains p) : scope.shared p :=
    layout.textOwned p h
  have sha (p : Addr) (h : (hashClosure base).Contains p) : scope.shared p :=
    layout.shaOwned p h
  have executable (p : Addr) (before : s.mem.canExec p 1 = true) (held : scope.shared p) :
      out.mem.canExec p 1 = true := by
    simpa only [Arm64.Memory.canExec, Arm64.Memory.allPerm, Bool.and_true, ran.keepsPermissions (.inl held)]
      using before
  refine ⟨?_, ?_, image.shaRAM, fun p h => ran.keepsReadable (.inl (text p h)) (image.readText p h),
    fun p h => executable p (image.executeText p h) (text p h),
    fun p h => ran.keepsReadable (.inl (sha p h)) (image.readSHA p h),
    fun p h => executable p (image.executeSHA p h) (sha p h)⟩
  · refine ⟨?_, image.wrapper.ram, ?_, image.wrapper.length⟩
    · intro i bound
      let p := expandBase base + BitVec.ofNat 64 i
      have region : (expandText base).Contains p := caller_region_contains_offset
        (expandText base) image.wrapper.ram.noWrap i (Nat.lt_of_lt_of_le bound image.wrapper.length)
      have val := sharedByte ran owner layout.separate (text p region)
      exact (congrArg UInt8.ofBitVec val).trans (image.wrapper.loaded i bound)
    · apply (Crypto.ARM64.Imported.allPerm_true_iff ..).mpr
      intro i fit
      let p := expandBase base + BitVec.ofNat 64 i
      have region : (expandMemory base out).text.Contains p := caller_region_contains_offset
        (expandText base) image.wrapper.ram.noWrap i fit
      change ((memoryView (expandMemory base out).policy out.mem).perm p).x = true
      rw [(expandMemory base out).viewPerm]
      unfold Crypto.Ed25519.Expand.Memory.policy
      rw [if_pos (Or.inl region)]
      rfl
  · apply Expand.RISCV64.sameSHAImage image.sha
    intro i fit
    let p := (hashClosure base).base + BitVec.ofNat 64 i
    have region : (hashClosure base).Contains p :=
      caller_region_contains_offset (hashClosure base) image.shaRAM.noWrap i fit
    have policy (u : CPU) : (expandMemory base u).policy p = some .rx := by
      unfold Crypto.Ed25519.Expand.Memory.policy
      rw [if_pos (Or.inr (show (expandMemory base u).shaText.Contains p from region))]
    change some ((expandMemory base out).policy p, out.mem.read8 p) =
      some ((expandMemory base s).policy p, s.mem.read8 p)
    rw [policy out, policy s, sharedByte ran owner layout.separate (sha p region)]


theorem Progress.dispatch {base root scope} {entry : Entry base root scope} {env tick events m s}
    (pre : Progress entry env tick events m s) (stage : Stage)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart stage)) :
    ∃ next out, Progress entry env tick (events ++ observePolyCode (Segment.call stage).code s) next out ∧
      ChildEntry stage base s out ∧ (∀ r, (r = 3#5 ∨ r = 4#5) → out.reg r = s.reg r) ∧
      (∀ p, scope.protected p → out.mem.read8 p = s.mem.read8 p) := by
  have even := stageEven entry.layout.expand.baseAligned pc (by cases stage <;> decide)
  obtain ⟨next, out, ran, state, system, abi, owned, platform, memory⟩ :=
    RISCV64.dispatch stage (entry.layout.advance pre.ran pre.owned) pc even env
      (tick + events.length) m pre.board pre.state
  exact ⟨next, out, pre.append ran state system owned, abi, platform, memory⟩

#print axioms saveRun

end Crypto.Ed25519.Sign.RISCV64
