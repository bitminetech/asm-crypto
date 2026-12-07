import Proofs.P256PointDouble.RISCVResources

namespace Crypto.P256.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta allPerm_true_iff read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (loaded CodeGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad.RISCV64 (FieldEffect fieldCode fieldImage fieldRun fieldMemory)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

private theorem replay_perms {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events}
    (run : Replay bytes base s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s t op events _ _ _ ih => exact ih.trans (op.permissions s p)

private theorem replay_available {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events}
    (run : Replay bytes base s events t) (a : Access) (ok : a.permitted s.mem = true) :
    a.permitted t.mem = true := by
  induction run with
  | nil => exact ok
  | @step s t op events _ _ _ ih => exact ih (op.permitted_after s a ok)

private theorem replay_protected {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events}
    (run : Replay bytes base s events t) (p : Addr) (exec : (s.mem.perm p).x = true) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t op events _ permits _ ih =>
    have unchanged := op.permissions s p
    have old := op.protected_cell s p permits (by simp [exec])
    exact (ih (by simpa only [unchanged] using exec)).trans old

private theorem replay_image {bytes code : List (Array UInt8)} {base start : Addr} {s t : CPU} {events}
    (run : Replay bytes base s events t) (image : loaded code start s) (exec : CodeGrants code start s) :
    loaded code start t ∧ CodeGrants code start t := by
  have permissions := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (replay_perms run) (·.x) start (byteLength code)
  refine ⟨?_, ⟨exec.align, by simpa only [Arm64.Memory.canExec, permissions] using exec.executable⟩⟩
  intro j inBounds
  have isExec := (allPerm_true_iff s.mem (·.x) _ _).mp exec.executable j inBounds
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ (replay_protected run _ isExec))).trans (image j inBounds)

private theorem literal_frame {base : Addr} {i : CallIndex} {s : CPU} {words}
    (entry : Entered base i s (entered i s)) (work : Resources base s)
    (effect : FieldEffect (operation i).kind (entered i s) (performed i s) words)
    (p : Addr) (inside : (modulusRegion s).Contains p) :
    (performed i s).mem.cells p = s.mem.cells p := by
  let a := entered i s
  have notWritten : ¬(slotRegion s (operation i).dst).Contains p :=
    fun hit => work.modulusSeparate _ (destination_local i) p ⟨hit, inside⟩
  have distance := caller_outside_delta _ (work.geometry.valid _) p notWritten
  have first : (performed i s).mem.cells p = (fieldMemory (operation i).kind a).cells p := by
    rw [effect.memory, entry.output]
    exact writeWords_outside _ _ _ 4 p distance
  have saved : (fieldMemory (operation i).kind a).cells p = s.mem.cells p := by
    cases kind : (operation i).kind with
    | add => exact congrArg (fun m => m.cells p) entry.memory
    | sub => exact congrArg (fun m => m.cells p) entry.memory
    | mul =>
      have stack := child_stack entry work
      have shape : Crypto.P256.ModMul.RISCV64.stackRegion a = scratch s := by
        simp [Crypto.P256.ModMul.RISCV64.stackRegion, Crypto.P256.ModMul.RISCV64.savedStack, scratch]
        exact entry.stack
      have apart : ¬(Crypto.P256.ModMul.RISCV64.stackRegion a).Contains p := by
        rw [shape]
        exact fun h => work.scratchModulus p ⟨h, inside⟩
      exact (Crypto.P256.ModMul.RISCV64.save_outside a stack.valid p apart).trans
        (congrArg (fun m => m.cells p) entry.memory)
  exact first.trans saved

theorem resources_after {base : Addr} {i : CallIndex} {s : CPU} {words} {events}
    (entry : Entered base i s (entered i s)) (work : Resources base s)
    (body : Replay (fieldImage (operation i).kind) (branchTarget base i) (entered i s) events (performed i s))
    (result : FieldEffect (operation i).kind (entered i s) (performed i s) words) :
    Resources base (performed i s) := by
  let a := entered i s
  let t := performed i s
  have stackReg : t.reg 2 = s.reg 2 := result.stack.trans entry.stack
  have poolReg : t.reg 27 = s.reg 27 := result.pool.trans entry.parentModulus
  have coeffReg : t.reg 26 = s.reg 26 := (keeps_coefficient _ a).trans entry.parentCoefficient
  have ptr (slot : Slot) : argumentAddress t slot = argumentAddress s slot := by
    simp only [argumentAddress, stackReg, coeffReg]
  have regions (slot : Slot) : slotRegion t slot = slotRegion s slot := by
    simp [slotRegion, ptr]
  have tableRegion : modulusRegion t = modulusRegion s := by
    unfold modulusRegion
    rw [poolReg]
  have scratchRegion : scratch t = scratch s := by
    unfold scratch
    rw [stackReg]
  have stable := literal_frame entry work result
  have modulusValue : (readLimbs t.mem (t.reg 27)).value = prime := by
    rw [poolReg]
    have same := Crypto.P256.PointLoad.read_limbs_on work.modulusValid stable 0 (by change 0 + 32 ≤ 40; decide)
    have keep : readLimbs t.mem (s.reg 27) = readLimbs s.mem (s.reg 27) := by
      simpa only [modulusRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same
    rw [keep]
    exact work.modulus
  have inverseValue : (t.mem.read64 (t.reg 27 + 32#64)).toNat = 1 := by
    rw [poolReg]
    have same := Crypto.P256.PointLoad.read_word_on work.modulusValid stable 32 (by change 32 + 8 ≤ 40; decide)
    exact (congrArg BitVec.toNat same).trans work.inverseWord
  have available (access : Access) (before : access.permitted s.mem = true) :
      access.permitted t.mem = true := by
    apply replay_available body
    rw [entry.memory]
    exact before
  have images {img start} (image : loaded img start s) (grant : CodeGrants img start s) :
      loaded img start t ∧ CodeGrants img start t := by
    have aLoaded : loaded img start a := by
      intro off bounded
      have source := image off bounded
      change UInt8.ofBitVec (a.mem.read8 _) = _
      rw [entry.memory]
      exact source
    have aExec : CodeGrants img start a := ⟨grant.align, by rw [entry.memory]; exact grant.executable⟩
    exact replay_image body aLoaded aExec
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, scratchRegion.symm ▸ work.scratchValid, ?_, ?_,
    tableRegion.symm ▸ work.modulusValid, ?_, modulusValue, inverseValue,
    (images work.parent work.parentExec).1, (images work.parent work.parentExec).2,
    fun k => (images (work.child k) (work.childExec k)).1, fun k => (images (work.child k) (work.childExec k)).2⟩
  · intro slot; rw [regions]; exact work.geometry.valid slot
  · intro i j distinct; rw [regions, regions]; exact work.geometry.disjoint i j distinct
  · intro slot off align fits; rw [ptr]; exact available _ (work.slotRead slot off align fits)
  · intro slot off writable align fits; rw [ptr]; exact available _ (work.slotWrite slot off writable align fits)
  · intro off align fits; rw [poolReg]; exact available _ (work.tableRead off align fits)
  · intro off align fits; rw [scratchRegion]; exact available _ (work.saveRead off align fits)
  · intro off align fits; rw [scratchRegion]; exact available _ (work.saveWrite off align fits)
  · intro slot; rw [scratchRegion, regions]; exact work.scratchSlots slot
  · rw [scratchRegion, tableRegion]; exact work.scratchModulus
  · intro slot regular; rw [regions, tableRegion]; exact work.modulusSeparate slot regular

end Crypto.P256.PointDouble.RISCV64
