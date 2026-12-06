import Proofs.SHA512Block.X86OneBlockStop

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 read64_write64)
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link restored_live)
open Crypto.Poly1305.X86_64 (callerStack caller_leave_execution)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Reference.SHA512Block (compress)

def frameCount (s : Cpu) := s.regs.get .rsp + 640#64

structure OneBlockPlacement (base : Val) (authority : Authority) (s : Cpu) where
  save : FragmentPlacement base authority s blockEnterCode
  guard : FragmentPlacement base authority (blockSaved s) blockGateCode
  setup : FragmentPlacement base authority (blockPassed s) blockSetupCode
  compressor : CompressionPlacement base authority (blockPrepared s)
  stop : FragmentPlacement base authority (blockCompressed s) blockLoopEndCode
  ret : FragmentPlacement base authority (blockReturning s) blockRestoreCode

theorem oneBlock_replays (base : Val) (authority : Authority) (s : Cpu)
    (place : OneBlockPlacement base authority s) : BlockPhase base authority s (blockReturned s) := by
  have first := BlockPhase.fragment place.save
  have gate := BlockPhase.fragment place.guard
  have setup := BlockPhase.fragment place.setup
  have internal := compressor_replays base authority (blockPrepared s) place.compressor
  have stop := BlockPhase.fragment place.stop
  have leave := BlockPhase.fragment place.ret
  exact first.trans (gate.trans (setup.trans (internal.trans (stop.trans leave))))

structure OneBlockData (s : Cpu) : Prop where
  count : s.regs.get .rdx = 1#64
  live : s.ms = none
  compress : CompressionInput (blockPrepared s)
  countAway : ∀ i : Fin 8, 64 ≤
    (frameCount (blockPrepared s) + BitVec.ofNat 64 i.val - hashAddress (blockPrepared s)).toNat
  digestAway : ∀ i : Fin 8, ∀ j : Fin 8, 8 ≤
    (digestWordAddress (blockPrepared s) i.val + BitVec.ofNat 64 j.val - frameCount (blockCompressed s)).toNat
  returnCanonical : canonical ((blockReturning s).mem.readSize .q ((blockReturning s).regs.get .rsp + 648#64 + 48#64)) = true

private theorem preparedCount (s : Cpu) (count : s.regs.get .rdx = 1#64) (live : s.ms = none) :
    (blockPrepared s).mem.readSize .q (frameCount (blockPrepared s)) = 1#64 := by
  have start := blockPrepared_effect s count live
  unfold frameCount
  rw [start.stack, start.memory]
  exact read64_write64 _ _ _

private theorem stack_counter (s : Cpu) (j : Fin 8) :
    640 ≤ (frameCount s + BitVec.ofNat 64 j.val - s.regs.get .rsp).toNat := by
  unfold frameCount
  rw [BitVec.add_assoc, BitVec.add_comm (s.regs.get .rsp), BitVec.add_sub_cancel, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

set_option maxRecDepth 8192 in
theorem compressedCountOf (s : Cpu) (count : s.regs.get .rdx = 1#64) (live : s.ms = none)
    (data : CompressionInput (blockPrepared s))
    (countAway : ∀ i : Fin 8, 64 ≤
      (frameCount (blockPrepared s) + BitVec.ofNat 64 i.val - hashAddress (blockPrepared s)).toNat) :
    (blockCompressed s).mem.readSize .q (frameCount (blockCompressed s)) = 1#64 := by
  have progress := compressorDigest_progress (blockPrepared s) data
  have ptr : frameCount (blockCompressed s) = frameCount (blockPrepared s) := by
    unfold frameCount blockCompressed
    rw [progress.stack]
  rw [ptr, ← preparedCount s count live, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  exact progress.outside _ (stack_counter (blockPrepared s) j) (countAway j)

structure OneBlockResult (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  digest : ∀ i : Fin 8, out.mem.readSize .q (digestWordAddress (blockPrepared s) i.val) =
    (compress (initialBlock (blockPrepared s)) (inputHash (blockPrepared s))).words.get i

private theorem counted_digest (inBlock finished tail out : Cpu) (i : Fin 8)
    (afterReturn : out.mem = tail.mem) (stop : BlockStopView finished tail)
    (away : ∀ j : Fin 8, 8 ≤ (digestWordAddress inBlock i.val + BitVec.ofNat 64 j.val - frameCount finished).toNat) :
    out.mem.readSize .q (digestWordAddress inBlock i.val) = finished.mem.readSize .q (digestWordAddress inBlock i.val) := by
  rw [afterReturn, stop.memory, byteView_read64, byteView_read64, Crypto.X86_64.byteView_write64]
  apply read64_eq_of_cells
  intro j
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (away j)

private theorem returnBlock (initial tail : Cpu)
    (sp : tail.regs.get .rsp = callerStack initial 648#64) (live : tail.ms = none)
    (target : canonical (tail.mem.readSize .q (tail.regs.get .rsp + 648#64 + 48#64)) = true) :
    let returned := run blockRestoreCode tail
    returned.regs.get .rsp = initial.regs.get .rsp + 8#64 ∧ returned.ms = none ∧ returned.mem = tail.mem := by
  have actual : run blockRestoreCode tail = restoredState tail 648#64 7 := caller_leave_execution tail _ _ live target
  have restored := restored_stack_and_link tail 648#64 7
  dsimp only
  rw [actual]
  refine ⟨?_, (restored_live _ _ _).trans live, restored.2.2⟩
  rw [restored.1, sp, callerStack, BitVec.sub_add_cancel, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem returningView (s : Cpu) (inv : OneBlockData s) : BlockStopView (blockCompressed s) (blockReturning s) := by
  have live : (blockCompressed s).ms = none := (compressorDigest_progress (blockPrepared s) inv.compress).live
  exact blockStop_effect (blockCompressed s) live (compressedCountOf s inv.count inv.live inv.compress inv.countAway)

set_option maxRecDepth 8192 in
private theorem returnedView (s : Cpu) (inv : OneBlockData s) :
    (blockReturned s).regs.get .rsp = s.regs.get .rsp + 8#64 ∧ (blockReturned s).ms = none ∧
      (blockReturned s).mem = (blockReturning s).mem := by
  have start := blockPrepared_effect s inv.count inv.live
  have step := compressorDigest_progress (blockPrepared s) inv.compress
  have stop := returningView s inv
  have sp : (blockReturning s).regs.get .rsp = callerStack s 648#64 := stop.stack.trans (step.stack.trans start.stack)
  exact returnBlock s (blockReturning s) sp stop.live inv.returnCanonical

set_option maxRecDepth 8192 in
private theorem returnedDigest (s : Cpu) (inv : OneBlockData s) (i : Fin 8) :
    (blockReturned s).mem.readSize .q (digestWordAddress (blockPrepared s) i.val) =
      (compress (initialBlock (blockPrepared s)) (inputHash (blockPrepared s))).words.get i := by
  have memory := (returnedView s inv).2.2
  have kept := counted_digest (blockPrepared s) (blockCompressed s) (blockReturning s) (blockReturned s) i
    memory (returningView s inv) (inv.digestAway i)
  exact kept.trans (compressorDigest_reference (blockPrepared s) inv.compress i)

theorem oneBlock_result (s : Cpu) (inv : OneBlockData s) : OneBlockResult s (blockReturned s) :=
  ⟨(returnedView s inv).1, (returnedView s inv).2.1, returnedDigest s inv⟩

private theorem restored_rip (tail : Cpu) (live : tail.ms = none)
    (canonicalLink : canonical (tail.mem.readSize .q (tail.regs.get .rsp + 648#64 + 48#64)) = true) :
    (run blockRestoreCode tail).rip = tail.mem.readSize .q (tail.regs.get .rsp + 648#64 + 48#64) := by
  have exactCode : run blockRestoreCode tail = restoredState tail 648#64 7 :=
    caller_leave_execution tail 648#64 7 live canonicalLink
  exact (congrArg Cpu.rip exactCode).trans (restored_stack_and_link tail 648#64 7).2.1

private theorem linkedBlockReturn (s tail : Cpu)
    (sp : tail.regs.get .rsp = callerStack s 648#64)
    (live : tail.ms = none)
    (canonicalLink : canonical (tail.mem.readSize .q (tail.regs.get .rsp + 648#64 + 48#64)) = true)
    (link : tail.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)) :
    (run blockRestoreCode tail).rip = s.mem.readSize .q (s.regs.get .rsp) := by
  have index : tail.regs.get .rsp + 648#64 + 48#64 = s.regs.get .rsp := by
    rw [sp, callerStack, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
  exact (restored_rip tail live canonicalLink).trans ((congrArg (tail.mem.readSize .q) index).trans link)

set_option maxRecDepth 8192 in
private theorem resultStackBeforeReturn (s : Cpu) (inv : OneBlockData s) :
    (blockReturning s).regs.get .rsp = callerStack s 648#64 := by
  have start := blockPrepared_effect s inv.count inv.live
  have state := compressorDigest_progress (blockPrepared s) inv.compress
  have stop := returningView s inv
  exact stop.stack.trans (state.stack.trans start.stack)

attribute [local irreducible] blockReturning blockCompressed run

set_option maxRecDepth 8192 in
theorem blockReturned_rip (s : Cpu) (inv : OneBlockData s)
    (link : (blockReturning s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)) :
    (blockReturned s).rip = s.mem.readSize .q (s.regs.get .rsp) :=
  linkedBlockReturn s (blockReturning s) (resultStackBeforeReturn s inv)
    (returningView s inv).live inv.returnCanonical link

end Crypto.SHA512Block.X86_64
