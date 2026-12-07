import Proofs.SHA512Final.RISCV64Borrow
import Proofs.SHA512Blocks.RISCV64OrdinaryExtraClear

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Poly1305.RISCV64 (Op execute execute_grants dataEvents aligned_add)
open Crypto.SHA512Block.RISCV64 (scalar SegmentAccess seedFinalizeEntered)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText)

open Crypto.SHA512OneShot.RISCV64 (clearWord clearSetup clearPrefix clearPrefix_effect)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase forwardEven)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (BorrowScope)
open Crypto.Reference.SHA512Final (Input)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.SHA512Blocks.RISCV64 (Subcall)

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.final
private abbrev imageBytes := byteLength image + 2

private theorem clearAccess (s : CPU) :
    dataEvents clearWord s = [.write (s.reg 18#5 + s.reg 5#5) .double] := by
  simp (config := {decide := true}) [clearWord, dataEvents, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_comm]

private theorem prefixWrite (s : CPU) (n : Nat) (p : Addr) :
    (clearPrefix s n).mem.canWrite p 8 = s.mem.canWrite p 8 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (execute_grants clearWord (clearPrefix s n) p 8).1.trans ih

set_option maxRecDepth 8192 in
private def clearWord_fromText {base : Addr} {s : CPU} (m : ClearMemory base s) (j : Fin 14)
    (text : CallerText image base imageBytes (clearPrefix s j.val)) :
    SegmentAccess clearWordImage clearWord (clearPrefix s j.val) (clearPrefix s (j.val+1)) := by
  let before := clearPrefix s j.val
  have point := clearPrefix_effect s m.start m.limit j.val (Nat.le_of_lt j.isLt)
  have pc : before.pc = s.pc := by
    rw [show before.pc = _ from point.cursor, if_neg (Nat.ne_of_lt j.isLt), BitVec.add_zero]
  have ar : before.reg 18#5 = s.reg 18#5 := point.regs _ (by decide) (by decide)
  have rewritten : dataEvents clearWord before = [.write (s.reg 18#5 + BitVec.ofNat 64 (8*j.val)) .double] := by
    rw [clearAccess, ar, point.index]
  have grants (a : Access) (present : a ∈ dataEvents clearWord before) :
      a.permitted before.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [rewritten, List.mem_singleton] at present
    subst a
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
    have offset : (BitVec.ofNat 64 (8*j.val)).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨⟨aligned_add _ _ m.aligned offset, ?_⟩, m.ram.offset (k := 8*j.val) (size := 8)
      (by have := j.isLt; omega) (by decide)⟩
    exact (prefixWrite s j.val _).trans (m.write j.val j.isLt)
  have split : image.take 41 ++ clearWordImage ++ image.drop 45 = image := by decide +kernel
  exact segmentFromLoadedText base (image.take 41) clearWordImage (image.drop 45)
    clearWord (pc.trans m.pc) ((congrArg (fun p : Addr => p.toNat % 2) pc).trans m.even)
    (by rw [split]; exact text.loaded) imageBytes text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (fun a h => (grants a h).1) (fun a h => (grants a h).2)

private theorem clearPrefix_text {base : Addr} {s : CPU} (m : ClearMemory base s) (n : Nat) (fits : n ≤ 14) :
    CallerText image base imageBytes (clearPrefix s n) := by
  induction n with
  | zero => exact m.text
  | succ n ih =>
    have text := ih (by omega)
    exact text.segment (clearWord_fromText m ⟨n, by omega⟩ text) (by decide +kernel) rfl


private theorem clearPrepared (s : CPU) :
    let out := execute clearSetup s
    out.pc = s.pc + 6#64 ∧ out.reg 5#5 = 0#64 ∧ out.reg 6#5 = 112#64 ∧ out.reg 18#5 = s.reg 18#5 := by
  simp (config := {decide := true}) [clearSetup, execute, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]


open Crypto.SHA512Block.RISCV64 (ScopedSeedPhase)
open Crypto.SHA512OneShot.RISCV64 (clearSecondBlock clearSecondBlock_keeps)

theorem extra_return_replays {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (long : 112 ≤ input.count.toNat % 128) :
    BorrowedPhase scope.protected s (extraReturned (chosen s input)) := by
  obtain ⟨a, first⟩ := extra_call_replays entry.toDispatchEntry scope permissions long
  have after := permissions.preserved first.permissions
  have compressor := extra_borrow entry scope permissions long
  obtain ⟨b, second, _, _⟩ := compressor.publicTrace compressor after after ⟨rfl, fun _ _ => rfl⟩
  exact ⟨a ++ b, first.append second⟩

set_option maxRecDepth 16384 in
noncomputable def clear_setup {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (long : 112 ≤ input.count.toNat % 128) :
    SegmentAccess clearSetupImage clearSetup (extraReturned (chosen s input)) (clearStart (chosen s input)) := by
  let back := extraReturned (chosen s input)
  obtain ⟨_, path⟩ := extra_return_replays entry scope permissions long
  let text := (Classical.choice entry.text).native path
  have pc : back.pc = base + 108#64 :=
    (extra_borrow entry scope permissions long).abi.pc.trans (extra_dispatch entry.toDispatchEntry scope permissions long).link
  have even : back.pc.toNat % 2 = 0 := pc.symm ▸ forwardEven base 108 entry.aligned (by decide)
  have split : image.take 39 ++ clearSetupImage ++ image.drop 41 = image := by decide +kernel
  exact segmentFromLoadedText base (image.take 39) clearSetupImage (image.drop 41) clearSetup
    pc even (by rw [split]; exact text.loaded) imageBytes text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

set_option maxRecDepth 16384 in
theorem clear_start_replays {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (long : 112 ≤ input.count.toNat % 128) :
    BorrowedPhase scope.protected s (clearStart (chosen s input)) := by
  obtain ⟨a, front⟩ := extra_return_replays entry scope permissions long
  have setup : ScopedSeedPhase scope (extraReturned (chosen s input)) (clearStart (chosen s input)) :=
    ScopedSeedPhase.segment (clear_setup entry scope permissions long) clearSetup_checked.1 clearSetup_checked.2 clearSetup_decode
  obtain ⟨b, after⟩ := BorrowedPhase.fromSeed setup (permissions.preserved front.permissions)
  exact ⟨a ++ b, front.append after⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem clear_memory {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (long : 112 ≤ input.count.toNat % 128) :
    ClearMemory base (clearStart (chosen s input)) := by
  let phase := chosen s input
  let back := extraReturned phase
  let out := clearStart phase
  have shape := clearPrepared back
  have result := (extra_borrow entry scope permissions long).abi
  have view := selection_view entry.toPaddingEntry
  have dispatch := extra_dispatch entry.toDispatchEntry scope permissions long
  have pc : out.pc = base + 114#64 := by
    rw [show out.pc = _ from shape.1, show back.pc = _ from result.pc.trans dispatch.link, BitVec.add_assoc]
    rfl
  have buffer : out.reg 18#5 = s.reg 10#5 + 72#64 :=
    shape.2.2.2.trans ((result.saved 3).trans ((extraPreservedBuffer phase).trans view.buffer))
  obtain ⟨_, path⟩ := clear_start_replays entry scope permissions long
  have text := (Classical.choice entry.text).native path
  refine ⟨text, pc, pc.symm ▸ forwardEven base 114 entry.aligned (by decide), shape.2.1, shape.2.2.1, ?_, ?_, ?_⟩
  · rw [buffer]
    exact aligned_add _ _ entry.contextAligned (by decide)
  · rw [buffer]
    simpa only [BitVec.add_zero] using entry.bufferRAM.offset (k := 0) (size := 112) (by decide) (by decide)
  · intro j fits
    rw [buffer]
    change out.mem.allPerm (fun p => p.w && !p.x) _ 8 = true
    rw [allPerm_eq_of_perm path.permissions]
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_write s.mem (context s) entry.contextValid entry.stateWrite _ 8
      (by change 72 + 8 * j + 8 ≤ 200; omega)

noncomputable def extra_placement {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (long : 112 ≤ input.count.toNat % 128) :
    ExtraPlacement (chosen s input) :=
  let dispatch := extra_dispatch entry.toDispatchEntry scope permissions long
  let ready := clear_memory entry scope permissions long
  ⟨dispatch.buffers, dispatch.call, extra_borrow entry scope permissions long, clear_setup entry scope permissions long,
    fun i => clearWord_fromText ready i (clearPrefix_text ready i.val (Nat.le_of_lt i.isLt))⟩

def lengthReady (s : CPU) (input : Input) := lengthSite (seedFinalizeEntered s) input.count.toNat

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem length_replays {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (lengthReady s input) := by
  obtain ⟨first, picked⟩ := selection_replays entry.toPaddingEntry scope permissions
  unfold lengthReady lengthSite
  by_cases short : input.count.toNat % 128 < 112
  · rw [if_pos short]
    exact ⟨first, picked⟩
  · rw [if_neg short]
    obtain ⟨tail, added⟩ := extraFinal_borrowed (extra_placement entry scope permissions (Nat.le_of_not_gt short))
      (permissions.preserved picked.permissions)
    exact ⟨first ++ tail, picked.append added⟩

end Crypto.SHA512Final.RISCV64
