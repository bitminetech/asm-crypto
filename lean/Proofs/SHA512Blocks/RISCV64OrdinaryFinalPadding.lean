import Proofs.SHA512Blocks.RISCV64OrdinaryFinalMark
import Proofs.SHA512OneShot.RISCV64ZeroPad
import Proofs.SHA512OneShot.RISCV64ZeroPadSail

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.SHA512OneShot.RISCV64 (runZeroPad_result ZeroPadPlacement paddingPrefix_effect)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText forwardEven)

private abbrev finalPadImage := Crypto.SHA512CallerRebindImage.RISCV64.final
private abbrev finalPadBytes := Crypto.Keccak256.byteLength finalPadImage + 2

structure FinalPadMemory (base : Addr) (s : CPU) (start : Nat) : Prop where
  text : CallerText finalPadImage base finalPadBytes s
  pc : s.pc = base + 62#64
  even : s.pc.toNat % 2 = 0
  fits : start ≤ 128
  first : s.reg 5#5 = BitVec.ofNat 64 start
  stop : s.reg 28#5 = 128#64
  ram : RAMWindow (s.reg 18#5) 128
  writable : ∀ j < 128, s.mem.canWrite (s.reg 18#5 + BitVec.ofNat 64 j) 1 = true

private theorem padStoreEvents (s : CPU) :
    dataEvents seedPadBody s = [.write (s.reg 18#5 + s.reg 5#5) .byte] := by
  simp (config := {decide := true}) [seedPadBody, dataEvents, Crypto.SHA512Block.RISCV64.scalar,
    Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.reg]

private theorem padKeepsWrite (s : CPU) (n : Nat) (p : Addr) :
    (runSeedZeroPad s n).mem.canWrite p 1 = s.mem.canWrite p 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (execute_grants seedPadCycle (runSeedZeroPad s n) p 1).1.trans ih

set_option maxRecDepth 8192 in
private theorem guard_fromText {base : Addr} {s : CPU} {start : Nat} (entry : FinalPadMemory base s start)
    (n : Nat) (fit : n ≤ 128 - start) (text : CallerText finalPadImage base finalPadBytes (runSeedZeroPad s n)) :
    SegmentAccess seedPadGuardImage [seedPadGuard] (runSeedZeroPad s n) (seedPadGuard.step (runSeedZeroPad s n)) := by
  have view := runZeroPad_result s start 128 n entry.first entry.stop (by have := entry.fits; omega) (by decide)
  have split : finalPadImage.take 24 ++ seedPadGuardImage ++ finalPadImage.drop 25 = finalPadImage := by decide +kernel
  exact segmentFromLoadedText base (finalPadImage.take 24) seedPadGuardImage (finalPadImage.drop 25) [seedPadGuard]
    (view.pc.trans entry.pc) ((congrArg (fun pc : Addr => pc.toNat % 2) view.pc).trans entry.even)
    (by rw [split]; exact text.loaded) finalPadBytes text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

private theorem openGuard (s : CPU) (more : s.reg 5#5 < s.reg 28#5) :
    seedPadGuard.step s = s.advance 4 := by
  have test : Crypto.RISCV64.Branch.taken .geu (s.reg 5#5) (s.reg 28#5) = false := by
    unfold Crypto.RISCV64.Branch.taken
    simp [BitVec.ult_eq_decide, BitVec.lt_def.mp more]
  simp [seedPadGuard, Crypto.SHA512Block.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, test]

set_option maxRecDepth 8192 in
private theorem body_fromText {base : Addr} {s : CPU} {start : Nat} (entry : FinalPadMemory base s start)
    (n : Nat) (fit : n < 128 - start) (text : CallerText finalPadImage base finalPadBytes (seedPadGuard.step (runSeedZeroPad s n))) :
    SegmentAccess seedPadBodyImage seedPadBody (seedPadGuard.step (runSeedZeroPad s n))
      (execute seedPadBody (seedPadGuard.step (runSeedZeroPad s n))) := by
  let mid := runSeedZeroPad s n
  let phase := seedPadGuard.step mid
  have view := runZeroPad_result s start 128 n entry.first entry.stop (by have := entry.fits; omega) (by decide)
  have more : mid.reg 5#5 < mid.reg 28#5 := by
    rw [show mid.reg 5#5 = _ from view.index, show mid.reg 28#5 = _ from view.limit, entry.stop, BitVec.lt_def,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start + n < 2 ^ 64)]
    change start + n < 128
    omega
  have taken : phase = mid.advance 4 := openGuard mid more
  have pc : phase.pc = base + 66#64 := by
    rw [taken, Crypto.RISCV64.pc_advance, show mid.pc = _ from view.pc, entry.pc, BitVec.add_assoc]
    rfl
  have even : phase.pc.toNat % 2 = 0 := by
    rw [taken, Crypto.RISCV64.pc_advance, show mid.pc = _ from view.pc]
    exact forwardEven s.pc 4 entry.even (by decide)
  have addr : phase.reg 18#5 + phase.reg 5#5 = s.reg 18#5 + BitVec.ofNat 64 (start + n) := by
    rw [taken, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_advance, show mid.reg 5#5 = _ from view.index,
      show mid.reg 18#5 = _ from view.buffer]
  have mem : phase.mem = mid.mem := by rw [taken, Crypto.RISCV64.memory_advance]
  have grant (a : Access) (h : a ∈ dataEvents seedPadBody phase) :
      a.permitted phase.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [padStoreEvents, addr, List.mem_singleton] at h
    subst a
    have ok : mid.mem.canWrite (s.reg 18#5 + BitVec.ofNat 64 (start + n)) 1 = true :=
      (padKeepsWrite s n _).trans (entry.writable _ (by omega))
    exact ⟨by simpa [Access.permitted, Width.bytes, Nat.mod_one, mem] using ok,
      entry.ram.offset (k := start + n) (size := 1) (by omega) (by decide)⟩
  have split : finalPadImage.take 25 ++ seedPadBodyImage ++ finalPadImage.drop 29 = finalPadImage := by decide +kernel
  exact segmentFromLoadedText base (finalPadImage.take 25) seedPadBodyImage (finalPadImage.drop 29) seedPadBody
    pc even (by rw [split]; exact text.loaded) finalPadBytes text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (grant a h).1) (fun a h => (grant a h).2)

set_option maxRecDepth 8192 in
theorem seedZeroPad_keepsText {base : Addr} {s : CPU} {start : Nat} (entry : FinalPadMemory base s start) (n : Nat) (fit : n ≤ 128 - start) :
    CallerText finalPadImage base finalPadBytes (runSeedZeroPad s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have before := ih (by omega)
    have guard := guard_fromText entry n (by omega) before
    have after := before.segment guard (by decide +kernel) ((padGuard_state (runSeedZeroPad s n)).symm)
    have body := body_fromText entry n (by omega) after
    exact padCycle_step s n ▸ after.segment body (by decide +kernel) rfl

set_option maxRecDepth 8192 in
def finalZeroPad_fromMemory {base : Addr} {s : CPU} {start : Nat} (entry : FinalPadMemory base s start) : ZeroPadPlacement (128 - start) s := by
  refine ⟨fun i => guard_fromText entry i.val (by have := i.isLt; omega) (seedZeroPad_keepsText entry i.val (by have := i.isLt; omega)), ?_⟩
  intro i
  have before := seedZeroPad_keepsText entry i.val (by have := i.isLt; omega)
  have guard := guard_fromText entry i.val (by have := i.isLt; omega) before
  exact body_fromText entry i.val i.isLt (before.segment guard (by decide +kernel) ((padGuard_state (runSeedZeroPad s i.val)).symm))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3400000 in
theorem ordinaryFinalPadMemory {base : Addr} (c : Invocation base) :
    FinalPadMemory (base + 464#64) (execute seedFinalPrefix (markEntry c)) (c.message.bytes.size % 128 + 1) := by
  let s := markEntry c
  let out := execute seedFinalPrefix s
  let n := c.message.bytes.size
  let pad := regionSlice c.memory.frame 936 128
  have fit : 936 + 128 ≤ c.memory.frame.bytes := by change 936 + 128 ≤ 1184; decide
  have valid := regionSlice_valid c.memory.frame 936 128 c.caller.memory.frameValid fit
  have inside (p : Addr) (h : pad.Contains p) : c.memory.frame.Contains p :=
    regionSlice_inside c.memory.frame 936 128 c.caller.memory.frameValid fit p h
  have ram := c.spanRAM pad valid (by decide : 0 < 128) (fun p h => .inr (.inr (inside p h)))
  have write := c.spanWrite pad valid (fun p h => .inr (inside p h))
  have sGeom := markEntryGeometry c
  have view := paddingPrefix_effect s (BitVec.ofNat 64 n) (ordinaryFinalCount c)
  have pc : out.pc = base + 464#64 + 62#64 := by
    rw [show out.pc = _ from view.cursor, show s.pc = _ from sGeom.1, BitVec.add_assoc]
    rfl
  have even : out.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.add_assoc]
    exact forwardEven base 526 (by have := c.caller.imageAligned; omega) (by decide)
  have buf : out.reg 18#5 = pad.base := by
    rw [show out.reg 18#5 = _ from view.buffer, seedBuffer, show s.reg 10#5 = _ from sGeom.2.1]
    change c.view.reg 2#5 - 320#64 + 72#64 =
      c.view.reg 2#5 - 1184#64 + 936#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have code := c.codeSlice finalPadImage 464 finalPadBytes (by decide +kernel) (by decide +kernel)
    (by unfold finalPadBytes; omega) c.caller.code.finalCode
  obtain ⟨_, native⟩ := ordinaryFinalMarked_borrowed c
  have fits : n % 128 < 128 := Nat.mod_lt _ (by decide)
  refine ⟨code.native native, pc, even, Nat.succ_le_of_lt fits, ?_, view.limit, buf.symm ▸ ram, ?_⟩
  · rw [show out.reg 5#5 = _ from view.index, countMask, BitVec.ofNat_add]
  · intro j within
    rw [buf]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro k one
    have zero : k = 0 := by omega
    subst k
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rw [native.permissions]
    exact (allPerm_true_iff _ _ _ _).mp write j within

private theorem tailPaddingSize (n : Nat) : 128 - (n % 128 + 1) = padInstructions n := by
  unfold padInstructions
  omega

set_option maxRecDepth 16384 in
noncomputable def ordinaryPaddingPlacement {base : Addr} (c : Invocation base) :
    ZeroPadPlacement (padInstructions c.message.bytes.size) (execute seedFinalPrefix (markEntry c)) :=
  tailPaddingSize c.message.bytes.size ▸ finalZeroPad_fromMemory (ordinaryFinalPadMemory c)

set_option maxRecDepth 16384 in
theorem ordinaryPadded_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (paddedState (markEntry c) c.message.bytes.size) := by
  let s := execute seedFinalPrefix (markEntry c)
  let n := padInstructions c.message.bytes.size
  have plan := ordinaryPaddingPlacement c
  obtain ⟨head, marked⟩ := ordinaryFinalMarked_borrowed c
  have loop : ScopedSeedPhase c.memory.scope s (runSeedZeroPad s n) :=
    ScopedSeedPhase.loop n (runSeedZeroPad s) fun i => by
      have guard := padGuard_borrowed (scope := c.memory.scope) (runSeedZeroPad s i.val) (plan.guard (Fin.castSucc i))
      rw [padGuard_state] at guard
      have move := padBody_borrowed (scope := c.memory.scope) _ (plan.zero i)
      rw [padCycle_step] at move
      exact guard.trans move
  have stop := padGuard_borrowed (scope := c.memory.scope) _ (plan.guard (Fin.last n))
  rw [padGuard_state] at stop
  obtain ⟨tail, zeroed⟩ := BorrowedPhase.fromSeed (loop.trans stop) (c.scoped.preserved marked.permissions)
  exact ⟨head ++ tail, marked.append zeroed⟩

end Crypto.SHA512Blocks.RISCV64.Caller
