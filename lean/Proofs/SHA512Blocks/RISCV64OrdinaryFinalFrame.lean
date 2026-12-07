import Proofs.SHA512Blocks.RISCV64OrdinaryLastTrace
import Proofs.SHA512Blocks.RISCV64OrdinaryLengthCount
import Proofs.SHA512OneShot.FrameOffsets

namespace Crypto.SHA512Blocks.RISCV64.Caller

set_option backward.isDefEq.respectTransparency true

open Crypto.RISCV64 (CPU Addr)
open Crypto.SHA512Block.RISCV64
open Crypto.Poly1305.RISCV64 (execute caller_return_memory callerLeave)
open Crypto.SHA512OneShot.RISCV64 (padBlock padBlock_effect writeEncodedLength writeEncodedLength_result
  clearSecondBlock)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

structure FinalBodyGaps (sp output p : Addr) : Prop where
  compressor : 752 ≤ (p - (sp - 1184#64)).toNat
  count : 8 ≤ (p - (sp - 432#64 + 104#64)).toNat
  hash : 64 ≤ (p - (sp - 320#64)).toNat
  payload : 128 ≤ (p - (sp - 320#64 + 72#64)).toNat
  digest : 64 ≤ (p - output).toNat

private theorem padGeometry {base : Addr} (c : Invocation base) :
    padDone c = padBlock (markEntry c) ((BitVec.ofNat 64 c.message.bytes.size).toNat % 128) := by
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 2 ^ 64)]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem ordinarySelectedKeepsCell {base : Addr} (c : Invocation base) (p : Addr)
    (away : 128 ≤ (p - (c.view.reg 2#5 - 320#64 + 72#64)).toNat) :
    (chosenState c).mem.cells p = (markEntry c).mem.cells p := by
  let n := BitVec.ofNat 64 c.message.bytes.size
  have mark := markEntryGeometry c
  have pad := padBlock_effect (markEntry c) n (ordinaryFinalCount c)
  have choose := chooseEffect (padDone c) n (ordinaryPaddedView c).count
  have buffer : seedBuffer (markEntry c) = c.view.reg 2#5 - 320#64 + 72#64 := congrArg (· + 72#64) mark.2.1
  have safe : 128 ≤ (p - seedBuffer (markEntry c)).toNat := by rw [buffer]; exact away
  exact (congrArg (fun m : Arm64.Memory => m.cells p) choose.2.1).trans
    ((congrArg (fun u : CPU => u.mem.cells p) (padGeometry c)).trans (pad.outside p safe))

private theorem outsideCore {s : CPU} {sp p : Addr} (stack : s.reg 2#5 = sp - 432#64)
    (safe : 752 ≤ (p - (sp - 1184#64)).toNat) : outsideFrame s p := by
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
private theorem extraKeepsCell {base : Addr} (c : Invocation base) (p : Addr)
    (active : 112 ≤ tailLength c) (safe : FinalBodyGaps (c.view.reg 2#5) (c.view.reg 11#5) p) :
    (extraCleared (chosenState c)).mem.cells p = (chosenState c).mem.cells p := by
  let s := chosenState c
  let ready := extraBuffers s
  let core := extraEntry s
  let back := extraReturned s
  let done := extraCleared s
  have plan := ordinaryExtraDispatch c active
  have call := ordinaryExtraSubcall c active
  have view := ordinarySelectedView c
  have readyControl := passBuffers_effect s
  have readyStack : ready.reg 2#5 = c.view.reg 2#5 - 432#64 := readyControl.2.1.trans view.stack
  have countSafe : 8 ≤ (p - (ready.reg 2#5 + 104#64)).toNat := by rw [readyStack]; exact safe.count
  have hashSafe : 64 ≤ (p - core.reg 10#5).toNat := by rw [show core.reg 10#5 = _ from plan.state]; exact safe.hash
  have buffer := (call.abi.saved 3).trans ((extraPreservedBuffer s).trans view.buffer)
  have bufferSafe : 112 ≤ (p - back.reg 18#5).toNat := by
    rw [show back.reg 18#5 = _ from buffer]
    exact (by decide : 112 ≤ 128).trans safe.payload
  have after : done.mem = Crypto.HMACSHA256.ARM64.writeWords back.mem (back.reg 18#5) (fun _ => 0#64) 14 :=
    (clearSecondBlock back).2
  have stored : core.mem = ready.mem.write64 (ready.reg 2#5 + 104#64) (ready.reg 12#5) :=
    (extraDispatch_effect ready).2.2.2.2.2.2
  generalize lastMem : (extraCleared (chosenState c)).mem = finalState
  generalize firstMem : (chosenState c).mem = selectedState
  have endMem := keepClearedCell back.mem p (back.reg 18#5) bufferSafe finalState (lastMem.symm.trans after)
  have frame : outsideFrame core p := @outsideCore core (c.view.reg 2#5) p plan.stack safe.compressor
  have shape : back = returned core 1 := rfl
  have shared : back.mem.cells p = core.mem.cells p :=
    @extraBorrowKeepsByte core back call shape p frame hashSafe
  have initial := keepStoredCell ready.mem p (ready.reg 2#5 + 104#64) (ready.reg 12#5) countSafe core.mem stored
  have original := congrArg (fun m : Arm64.Memory => m.cells p) (readyControl.2.2.2.2.2.trans firstMem)
  exact endMem.trans (shared.trans (initial.trans original))

set_option maxRecDepth 16384 in
theorem ordinaryLengthKeepsCell {base : Addr} (c : Invocation base) (p : Addr)
    (safe : FinalBodyGaps (c.view.reg 2#5) (c.view.reg 11#5) p) :
    (lengthEntry c).mem.cells p = (chosenState c).mem.cells p := by
  let cell := fun u : CPU => u.mem.cells p
  by_cases short : c.message.bytes.size % 128 < 112
  · exact congrArg cell (show lengthEntry c = chosenState c from if_pos short)
  · exact (congrArg cell (show lengthEntry c = extraCleared (chosenState c) from if_neg short)).trans
      (extraKeepsCell c p (Nat.le_of_not_gt short) safe)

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
theorem ordinaryEncodedLengthKeepsCell {base : Addr} (c : Invocation base) (p : Addr)
    (outside : 128 ≤ (p - (c.view.reg 2#5 - 320#64 + 72#64)).toNat) :
    (sealedLength (lengthEntry c)).mem.cells p = (lengthEntry c).mem.cells p :=
  sealedKeepsCallerCell (lengthEntry c) p (c.view.reg 2#5 - 320#64 + 72#64)
    (ordinaryLengthGeometry c).buffer outside

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinaryLastArgsKeepCell {base : Addr} (c : Invocation base) (p : Addr)
    (outside : 8 ≤ (p - (c.view.reg 2#5 - 432#64 + 104#64)).toNat) :
    (lastEntry (lengthEntry c)).mem.cells p = (sealedLength (lengthEntry c)).mem.cells p :=
  lastDispatchKeepsCell (lengthEntry c) p
    (Eq.mpr (congrArg (fun q : Addr => 8 ≤ (p - (q + 104#64)).toNat)
      (ordinaryLengthGeometry c).stack) outside)

private theorem lastCompressorKeeps (s : CPU) (p : Addr)
    (call : Subcall (lastEntry s) 1#64) (stack : outsideFrame (lastEntry s) p)
    (hash : 64 ≤ (p - (lastEntry s).reg 10#5).toNat) :
    (lastReturned s).mem.cells p = (lastEntry s).mem.cells p :=
  @extraBorrowKeepsByte (lastEntry s) (lastReturned s) call rfl p stack hash

set_option maxRecDepth 16384 in
private theorem lastCompressorKeepsCell {base : Addr} (c : Invocation base) (p : Addr)
    (stack : 752 ≤ (p - (c.view.reg 2#5 - 1184#64)).toNat)
    (hash : 64 ≤ (p - (c.view.reg 2#5 - 320#64)).toNat) :
    (lastReturned (lengthEntry c)).mem.cells p = (lastEntry (lengthEntry c)).mem.cells p := by
  let core := lastEntry (lengthEntry c)
  have place := ordinaryLastDispatch c
  have call : Subcall core 1#64 := ordinaryLastSubcall c
  have safe : 64 ≤ (p - core.reg 10#5).toNat :=
    Eq.mpr (congrArg (fun q : Addr => 64 ≤ (p - q).toNat) place.state) hash
  have frame : outsideFrame core p := @outsideCore core (c.view.reg 2#5) p place.stack stack
  exact lastCompressorKeeps (lengthEntry c) p call frame safe

set_option maxRecDepth 16384 in
theorem ordinaryLastKeepsCell {base : Addr} (c : Invocation base) (p : Addr)
    (safe : FinalBodyGaps (c.view.reg 2#5) (c.view.reg 11#5) p) :
    (lastReturned (lengthEntry c)).mem.cells p = (lengthEntry c).mem.cells p :=
  (lastCompressorKeepsCell c p safe.compressor safe.hash).trans
    ((ordinaryLastArgsKeepCell c p safe.count).trans (ordinaryEncodedLengthKeepsCell c p safe.payload))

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

private theorem digestResetIndexAt {base : Addr} (c : Invocation base) :
    (execute resetIndexCode (lastReturned (lengthEntry c))).reg 5#5 = 0#64 :=
  (ordinaryDigestGeometry c).index

private theorem digestResetDisjoint {base : Addr} (c : Invocation base) :
    DigestDisjoint (execute resetIndexCode (lastReturned (lengthEntry c))) :=
  (ordinaryDigestMemory c).disjoint

private theorem digestResetOutputAt {base : Addr} (c : Invocation base) :
    (execute resetIndexCode (lastReturned (lengthEntry c))).reg 9#5 = c.view.reg 11#5 :=
  (ordinaryDigestGeometry c).output

private theorem digestResetGap {base : Addr} (c : Invocation base) (p : Addr)
    (gap : 64 ≤ (p - c.view.reg 11#5).toNat) :
    64 ≤ (p - (execute resetIndexCode (lastReturned (lengthEntry c))).reg 9#5).toNat :=
  Eq.mpr (congrArg (fun q : Addr => 64 ≤ (p - q).toNat) (digestResetOutputAt c)) gap

set_option maxRecDepth 16384 in
private theorem digestStoresKeepCell {base : Addr} (c : Invocation base) (p : Addr)
    (outside : 64 ≤ (p - c.view.reg 11#5).toNat) :
    (emitFinal (lastReturned (lengthEntry c))).mem.cells p = (lastReturned (lengthEntry c)).mem.cells p :=
  digestResetKeepsCell (lastReturned (lengthEntry c)) (digestResetIndexAt c) (digestResetDisjoint c) p (digestResetGap c p outside)

attribute [local irreducible] emitFinal

private theorem finalStagesKeepCell {base : Addr} (c : Invocation base) (p : Addr)
    (safe : FinalBodyGaps (c.view.reg 2#5) (c.view.reg 11#5) p) :
    (lastReturned (lengthEntry c)).mem.cells p = (markEntry c).mem.cells p :=
  (ordinaryLastKeepsCell c p safe).trans ((ordinaryLengthKeepsCell c p safe).trans
    (ordinarySelectedKeepsCell c p safe.payload))

set_option maxRecDepth 16384 in
theorem ordinaryFinalBodyKeepsCell {base : Addr} (c : Invocation base) (p : Addr)
    (safe : FinalBodyGaps (c.view.reg 2#5) (c.view.reg 11#5) p) :
    (emitFinal (lastReturned (lengthEntry c))).mem.cells p = (markEntry c).mem.cells p :=
  (digestStoresKeepCell c p safe.digest).trans (finalStagesKeepCell c p safe)

end Crypto.SHA512Blocks.RISCV64.Caller
