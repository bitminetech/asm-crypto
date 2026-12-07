import Proofs.SHA512Final.RISCV64Clear
import Proofs.SHA512Blocks.RISCV64OrdinaryLengthPrelude

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.SHA512OneShot.RISCV64 (clearSecondBlock clearSecondBlock_keeps)
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace BorrowedPhase borrowedSegment_observed
  segmentFromLoadedText forwardEven)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)

structure LengthGeometry (base : Addr) (s : CPU) (input : Crypto.Reference.SHA512Final.Input) : Prop where
  pc : (lengthReady s input).pc = base + 128#64
  context : (lengthReady s input).reg 8#5 = s.reg 10#5
  buffer : (lengthReady s input).reg 18#5 = s.reg 10#5 + 72#64
  stack : (lengthReady s input).reg 2#5 = s.reg 2#5 - 112#64
  output : (lengthReady s input).reg 9#5 = s.reg 11#5

private theorem extraFrameRegisters (s : CPU) :
    let core := extraEntry s
    core.reg 8#5 = s.reg 8#5 ∧ core.reg 9#5 = s.reg 9#5 := by
  simp (config := {decide := true}) [extraEntry, extraBuffers, passBuffersCode, extraDispatchCode, storeCount, pointCount,
    countDispatch, execute, Crypto.SHA512Block.RISCV64.scalar, Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, CPU.write]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2600000 in
theorem length_geometry {base root input} (entry : BorrowEntry base root input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope root.mem) : LengthGeometry base root input := by
  let s := chosen root input
  let back := extraReturned s
  let length := input.count.toNat
  have view := selection_view entry.toPaddingEntry
  by_cases short : length % 128 < 112
  · have same : lengthReady root input = s := if_pos short
    refine ⟨(congrArg CPU.pc same).trans (view.pc.trans (congrArg _ (if_pos short))), ?_, ?_, ?_, ?_⟩
    · exact (congrArg (fun u : CPU => u.reg 8#5) same).trans view.context
    · exact (congrArg (fun u : CPU => u.reg 18#5) same).trans view.buffer
    · exact (congrArg (fun u : CPU => u.reg 2#5) same).trans view.stack
    · exact (congrArg (fun u : CPU => u.reg 9#5) same).trans view.digest
  · have long := Nat.le_of_not_gt short
    have same : lengthReady root input = extraCleared s := if_neg short
    have dispatch := extra_dispatch entry.toDispatchEntry scope permissions long
    have result := (extra_borrow entry scope permissions long).abi
    have effect := clearSecondBlock back
    have regs := extraFrameRegisters s
    have leavePC : back.pc = base + 108#64 := result.pc.trans dispatch.link
    have pc : (extraCleared s).pc = base + 128#64 := by
      rw [show (extraCleared s).pc = _ from effect.1, leavePC, BitVec.add_assoc]
      exact congrArg (base + ·) (show 108#64 + 20#64 = 128#64 from rfl)
    refine ⟨(congrArg CPU.pc same).trans pc, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (fun u : CPU => u.reg 8#5) same).trans
        ((clearSecondBlock_keeps back 8#5 (by decide) (by decide) (by decide)).trans
          ((result.saved 1).trans (regs.1.trans view.context)))
    · exact (congrArg (fun u : CPU => u.reg 18#5) same).trans
        ((clearSecondBlock_keeps back 18#5 (by decide) (by decide) (by decide)).trans
          ((result.saved 3).trans ((extraPreservedBuffer s).trans view.buffer)))
    · exact (congrArg (fun u : CPU => u.reg 2#5) same).trans
        ((clearSecondBlock_keeps back 2#5 (by decide) (by decide) (by decide)).trans
          (result.stack.trans dispatch.site.stack))
    · exact (congrArg (fun u : CPU => u.reg 9#5) same).trans
        ((clearSecondBlock_keeps back 9#5 (by decide) (by decide) (by decide)).trans
          ((result.saved 2).trans (regs.2.trans view.digest)))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
noncomputable def length_setup {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    SegmentAccess lengthSetupImage lengthSetupCore (lengthReady s input) (Crypto.SHA512OneShot.RISCV64.lengthStart (lengthReady s input)) := by
  let ready := lengthReady s input
  have f := length_geometry entry scope permissions
  obtain ⟨_, path⟩ := length_replays entry scope permissions
  let code := (Classical.choice entry.text).native path
  have even : ready.pc.toNat % 2 = 0 := f.pc.symm ▸ forwardEven base 128 entry.aligned (by decide)
  have payload : ready.reg 8#5 + 64#64 = s.reg 10#5 + 64#64 := congrArg (· + 64#64) f.context
  have read (a : Access) (used : a ∈ dataEvents lengthSetupCore ready) :
      a.permitted ready.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    have access (s : CPU) : dataEvents lengthSetupCore s = [.read (s.reg 8#5 + 64#64) .double] := rfl
    rw [access, List.mem_singleton] at used
    subst a
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
    rw [payload]
    exact ⟨⟨aligned_add _ _ entry.contextAligned (by decide), path.keepsRead _ _ entry.countRead⟩, entry.countRAM⟩
  have split : final.take 45 ++ lengthSetupImage ++ final.drop 50 = final := by decide +kernel
  exact segmentFromLoadedText base (final.take 45) lengthSetupImage (final.drop 50)
    lengthSetupCore f.pc even (by rw [split]; exact code.loaded) (byteLength final + 2) code.ram code.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (read a h).1) (fun a h => (read a h).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem length_setup_replays {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (Crypto.SHA512OneShot.RISCV64.lengthStart (lengthReady s input)) := by
  obtain ⟨_, prior⟩ := length_replays entry scope permissions
  have done := borrowedSegment_observed (length_setup entry scope permissions) (by decide +kernel) (by decide +kernel)
    lengthSetup_decode (permissions.preserved prior.permissions)
  exact ⟨_, prior.append done⟩

end Crypto.SHA512Final.RISCV64
