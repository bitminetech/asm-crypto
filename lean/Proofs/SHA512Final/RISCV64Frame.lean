import Proofs.SHA512Final.RISCV64Memory
import Proofs.SHA512Blocks.RISCV64OrdinaryFinalFrame
import Proofs.SHA512OneShot.FrameOffsets

namespace Crypto.SHA512Final.RISCV64

set_option backward.isDefEq.respectTransparency true

open Crypto.RISCV64 (CPU Addr)
open Crypto.Reference.SHA512Final (Input)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Blocks.RISCV64 (Subcall outsideFrame localBase returned)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.SHA512Block.RISCV64
open Crypto.Poly1305.RISCV64 (execute caller_return_memory callerLeave)
open Crypto.SHA512OneShot.RISCV64 (padBlock padBlock_effect writeEncodedLength writeEncodedLength_result
  clearSecondBlock)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

structure BodyGap (s : CPU) (p : Addr) : Prop where
  compressor : 752 ≤ (p - (s.reg 2#5 - 864#64)).toNat
  count : 8 ≤ (p - (s.reg 2#5 - 112#64 + 104#64)).toNat
  hash : 64 ≤ (p - s.reg 10#5).toNat
  payload : 128 ≤ (p - buffer s).toNat
  digest : 64 ≤ (p - s.reg 11#5).toNat

theorem selected_keeps_saved {base s input} (entry : PaddingEntry base s input) (p : Addr)
    (outside : 128 ≤ (p - buffer s).toNat) :
    (chosen s input).mem.cells p = (seedFinalizeEntered s).mem.cells p :=
  (congrArg (fun m : Arm64.Memory => m.cells p) (chosen_memory entry)).trans
    ((padded_effect entry).outside p ((congrArg (fun q : Addr => 128 ≤ (p - q).toNat)
      (padded_buffer s)).mpr outside))

private theorem outsideCore {s : CPU} {sp p : Addr} (stack : s.reg 2#5 = sp - 112#64)
    (safe : 752 ≤ (p - (sp - 864#64)).toNat) : outsideFrame s p := by
  unfold outsideFrame localBase Crypto.Poly1305.RISCV64.reservedStack
  rw [stack, BitVec.sub_sub]
  exact safe

private theorem keepStoredCell (s : Arm64.Memory) (p a v : Addr) (safe : 8 ≤ (p - a).toNat)
    (written : Arm64.Memory) (contents : written = s.write64 a v) :
    written.cells p = s.cells p :=
  (congrArg (fun m : Arm64.Memory => m.cells p) contents).trans (preservesOtherWord s a v p safe)

private theorem keepClearedCell (s : Arm64.Memory) (p a : Addr) (safe : 112 ≤ (p - a).toNat)
    (cleared : Arm64.Memory) (finished : cleared = Crypto.HMACSHA256.ARM64.writeWords s a (fun _ => 0#64) 14) :
    cleared.cells p = s.cells p :=
  (congrArg (fun m : Arm64.Memory => m.cells p) finished).trans (writeWords_outside s a _ 14 p safe)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
private theorem extraKeepsCell {base root input} (entry : BorrowEntry base root input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope root.mem) (p : Addr)
    (active : 112 ≤ input.count.toNat % 128) (safe : BodyGap root p) :
    (extraCleared (chosen root input)).mem.cells p = (chosen root input).mem.cells p := by
  let s := chosen root input
  let ready := extraBuffers s
  let core := extraEntry s
  let back := extraReturned s
  let done := extraCleared s
  have plan := extra_dispatch entry.toDispatchEntry scope permissions active
  have call := extra_borrow entry scope permissions active
  have view := selection_view entry.toPaddingEntry
  have readyControl := passBuffers_effect s
  have readyStack : ready.reg 2#5 = root.reg 2#5 - 112#64 := readyControl.2.1.trans view.stack
  have countSafe : 8 ≤ (p - (ready.reg 2#5 + 104#64)).toNat := by rw [readyStack]; exact safe.count
  have hashSafe : 64 ≤ (p - core.reg 10#5).toNat := by rw [show core.reg 10#5 = _ from plan.site.state]; exact safe.hash
  have buffer := (call.abi.saved 3).trans ((extraPreservedBuffer s).trans view.buffer)
  have bufferSafe : 112 ≤ (p - back.reg 18#5).toNat := by
    rw [show back.reg 18#5 = _ from buffer]
    exact (by decide : 112 ≤ 128).trans safe.payload
  have after : done.mem = Crypto.HMACSHA256.ARM64.writeWords back.mem (back.reg 18#5) (fun _ => 0#64) 14 :=
    (clearSecondBlock back).2
  have stored : core.mem = ready.mem.write64 (ready.reg 2#5 + 104#64) (ready.reg 12#5) :=
    (extraDispatch_effect ready).2.2.2.2.2.2
  generalize lastMem : (extraCleared (chosen root input)).mem = finalState
  generalize firstMem : (chosen root input).mem = selectedState
  have endMem := keepClearedCell back.mem p (back.reg 18#5) bufferSafe finalState (lastMem.symm.trans after)
  have frame : outsideFrame core p := @outsideCore core (root.reg 2#5) p plan.site.stack safe.compressor
  have shape : back = returned core 1 := rfl
  have shared : back.mem.cells p = core.mem.cells p :=
    @extraBorrowKeepsByte core back call shape p frame hashSafe
  have initial := keepStoredCell ready.mem p (ready.reg 2#5 + 104#64) (ready.reg 12#5) countSafe core.mem stored
  have original := congrArg (fun m : Arm64.Memory => m.cells p) (readyControl.2.2.2.2.2.trans firstMem)
  exact endMem.trans (shared.trans (initial.trans original))

set_option maxRecDepth 16384 in
theorem length_keeps_saved {base root input} (entry : BorrowEntry base root input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope root.mem) (p : Addr)
    (safe : BodyGap root p) :
    (lengthReady root input).mem.cells p = (chosen root input).mem.cells p := by
  let cell := fun u : CPU => u.mem.cells p
  by_cases short : input.count.toNat % 128 < 112
  · exact congrArg cell (show lengthReady root input = chosen root input from if_pos short)
  · exact (congrArg cell (show lengthReady root input = extraCleared (chosen root input) from if_neg short)).trans
      (extraKeepsCell entry scope permissions p (Nat.le_of_not_gt short) safe)

private theorem resetIndexMemory (s : CPU) : (execute resetIndexCode s).mem = s.mem := rfl

private theorem sealedKeepsCell (s : CPU) (p : Addr)
    (safe : 16 ≤ (p - (s.reg 18#5 + 112#64)).toNat) :
    (sealedLength s).mem.cells p = s.mem.cells p :=
  (congrArg (fun u : CPU => u.mem.cells p) (sealedLength_written s)).trans
    ((writeEncodedLength_result s _ rfl).outside p safe)

private theorem sealedKeepsStack (s : CPU) : (sealedLength s).reg 2#5 = s.reg 2#5 :=
  (congrArg (fun u : CPU => u.reg 2#5) (sealedLength_written s)).trans
    ((writeEncodedLength_result s _ rfl).regs _ (.inr (.inr (.inr rfl))))

private theorem lastDispatchKeepsCell (s : CPU) (p : Addr)
    (outside : 8 ≤ (p - (s.reg 2#5 + 104#64)).toNat) :
    (lastEntry s).mem.cells p = (sealedLength s).mem.cells p := by
  let sealed := sealedLength s
  let ready := lastBuffers s
  let core := lastEntry s
  have buffers := passBuffers_effect sealed
  have saved : ready.reg 2#5 = s.reg 2#5 := buffers.2.1.trans (sealedKeepsStack s)
  have slot := Eq.mpr (congrArg (fun sp : Addr => 8 ≤ (p - (sp + 104#64)).toNat) saved) outside
  have wrote : core.mem = ready.mem.write64 (ready.reg 2#5 + 104#64) (ready.reg 12#5) :=
    (lastDispatch_effect ready).2.2.2.2.2.2
  have prior : ready.mem = sealed.mem := buffers.2.2.2.2.2
  exact (keepStoredCell ready.mem p (ready.reg 2#5 + 104#64) (ready.reg 12#5) slot core.mem wrote).trans
    (congrArg (fun m : Arm64.Memory => m.cells p) prior)

private theorem sealedKeepsCallerCell (s : CPU) (p buffer : Addr)
    (located : s.reg 18#5 = buffer) (outside : 128 ≤ (p - buffer).toNat) :
    (sealedLength s).mem.cells p = s.mem.cells p :=
  sealedKeepsCell s p (Eq.mpr (congrArg (fun q : Addr => 16 ≤ (p - (q + 112#64)).toNat) located)
    (Crypto.SHA512OneShot.frameOffset p buffer 112 128 16 (by decide) (by decide) outside))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem encoded_keeps_saved {base root input} (entry : BorrowEntry base root input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope root.mem) (p : Addr)
    (outside : 128 ≤ (p - buffer root).toNat) :
    (sealedLength (lengthReady root input)).mem.cells p = (lengthReady root input).mem.cells p :=
  sealedKeepsCallerCell (lengthReady root input) p (buffer root)
    (length_geometry entry scope permissions).buffer outside

set_option maxRecDepth 16384 in
theorem last_args_keep {base root input} (entry : BorrowEntry base root input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope root.mem) (p : Addr)
    (outside : 8 ≤ (p - (root.reg 2#5 - 112#64 + 104#64)).toNat) :
    (lastEntry (lengthReady root input)).mem.cells p = (sealedLength (lengthReady root input)).mem.cells p :=
  lastDispatchKeepsCell (lengthReady root input) p
    (Eq.mpr (congrArg (fun q : Addr => 8 ≤ (p - (q + 104#64)).toNat)
      (length_geometry entry scope permissions).stack) outside)

private theorem lastCompressorKeeps (s : CPU) (p : Addr)
    (call : Subcall (lastEntry s) 1#64) (stack : outsideFrame (lastEntry s) p)
    (hash : 64 ≤ (p - (lastEntry s).reg 10#5).toNat) :
    (lastReturned s).mem.cells p = (lastEntry s).mem.cells p :=
  @extraBorrowKeepsByte (lastEntry s) (lastReturned s) call rfl p stack hash

set_option maxRecDepth 16384 in
private theorem lastCompressorKeepsCell {base root input} (entry : BorrowEntry base root input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope root.mem) (p : Addr)
    (stack : 752 ≤ (p - (root.reg 2#5 - 864#64)).toNat)
    (hash : 64 ≤ (p - root.reg 10#5).toNat) :
    (lastReturned (lengthReady root input)).mem.cells p = (lastEntry (lengthReady root input)).mem.cells p := by
  let core := lastEntry (lengthReady root input)
  have place := last_dispatch entry scope permissions
  have call : Subcall core 1#64 := last_borrow entry scope permissions
  have safe : 64 ≤ (p - core.reg 10#5).toNat :=
    Eq.mpr (congrArg (fun q : Addr => 64 ≤ (p - q).toNat) place.site.state) hash
  have frame : outsideFrame core p := @outsideCore core (root.reg 2#5) p place.site.stack stack
  exact lastCompressorKeeps (lengthReady root input) p call frame safe

set_option maxRecDepth 16384 in
theorem last_keeps_saved {base root input} (entry : BorrowEntry base root input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope root.mem) (p : Addr)
    (safe : BodyGap root p) :
    (lastReturned (lengthReady root input)).mem.cells p = (lengthReady root input).mem.cells p :=
  (lastCompressorKeepsCell entry scope permissions p safe.compressor safe.hash).trans
    ((last_args_keep entry scope permissions p safe.count).trans (encoded_keeps_saved entry scope permissions p safe.payload))

attribute [local irreducible] emitDigestWord

private theorem digestResetKeepsCell (s : CPU) (index : (execute resetIndexCode s).reg 5#5 = 0#64)
    (disjoint : DigestDisjoint (execute resetIndexCode s)) (p : Addr)
    (gap : 64 ≤ (p - (execute resetIndexCode s).reg 9#5).toNat) :
    (emitFinal s).mem.cells p = s.mem.cells p := by
  let start := execute resetIndexCode s
  have stores : (emitDigest start 8).mem.cells p = start.mem.cells p :=
    (emitDigest_effect start index disjoint 8 (by decide)).frame p gap
  have restore := resetIndexMemory s
  exact stores.trans (congrArg (fun m : Arm64.Memory => m.cells p) restore)

private theorem digest_frame_gap (back : CPU) (p output : Addr)
    (actual : (execute resetIndexCode back).reg 9#5 = output)
    (outside : 64 ≤ (p - output).toNat) :
    64 ≤ (p - (execute resetIndexCode back).reg 9#5).toNat :=
  (congrArg (fun q : Addr => 64 ≤ (p - q).toNat) actual).mpr outside

private theorem framed_digest_emit {base : Addr} (back : CPU) (p output : Addr)
    (memory : OrdinaryDigestMemory base (execute resetIndexCode back))
    (address : (execute resetIndexCode back).reg 9#5 = output)
    (outside : 64 ≤ (p - output).toNat) :
    (emitFinal back).mem.cells p = back.mem.cells p :=
  digestResetKeepsCell back memory.index memory.disjoint p (digest_frame_gap back p output address outside)

set_option maxRecDepth 16384 in
theorem digest_keeps_cell {base s input} (entry : DigestEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (p : Addr)
    (outside : 64 ≤ (p - s.reg 11#5).toNat) :
    (emitFinal (lastReturned (lengthReady s input))).mem.cells p = (lastReturned (lengthReady s input)).mem.cells p :=
  @framed_digest_emit base (lastReturned (lengthReady s input)) p (s.reg 11#5)
    (digest_memory entry scope permissions) (digest_geometry entry.toBorrowEntry scope permissions).output outside

private theorem saved_body_cells (out back ready stage initial : Arm64.Memory) (p : Addr)
    (e : out.cells p = back.cells p) (l : back.cells p = ready.cells p)
    (x : ready.cells p = stage.cells p) (s : stage.cells p = initial.cells p) :
    out.cells p = initial.cells p := e.trans (l.trans (x.trans s))

set_option maxRecDepth 16384 in
theorem body_keeps_saved {base s input} (entry : DigestEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (p : Addr) (safe : BodyGap s p) :
    (emitFinal (lastReturned (lengthReady s input))).mem.cells p = (seedFinalizeEntered s).mem.cells p :=
  saved_body_cells (emitFinal (lastReturned (lengthReady s input))).mem
    (lastReturned (lengthReady s input)).mem (lengthReady s input).mem (chosen s input).mem
    (seedFinalizeEntered s).mem p (digest_keeps_cell entry scope permissions p safe.digest)
    (last_keeps_saved entry.toBorrowEntry scope permissions p safe)
    (length_keeps_saved entry.toBorrowEntry scope permissions p safe)
    (selected_keeps_saved entry.toPaddingEntry p safe.payload)

end Crypto.SHA512Final.RISCV64
