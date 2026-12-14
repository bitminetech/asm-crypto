import Proofs.AES128CTR.X86ExpandSchedule

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (AES128Key)
open Crypto.HMACSHA256.X86_64 (pushedMemory store64_outside)
open Crypto.ARM64.Imported (region_store_delta)

def expandedWords (s : Cpu) : Cpu := runRawExpansion (expandPrepare s) 40
def expandScheduleStart (s : Cpu) : Cpu := step scheduleIndexReset (expandedWords s)
def executeExpandBody (s : Cpu) : Cpu := runScheduleRounds (expandScheduleStart s) 11

def expandOutputSlot (s : Cpu) (r : Fin 11) : Val := s.regs.get .rsi + BitVec.ofNat 64 (64 * r.val)

structure OutsideExpandWork (s : Cpu) (p : Val) : Prop where
  schedule : 704 ≤ (p - s.regs.get .rsi).toNat
  stack : 600 ≤ (p - (expandStack s - 360#64)).toNat

structure ExpandBodyAccess (base : Val) (s : Cpu) : Prop where
  input : ExpandKeyInput s
  constants : ExpansionConstants (expandPrepare s)
  raw : RawExpansionAccess base (expandPrepare s) 40
  rounds : ∀ i : Fin 11, ScheduleRoundAccess base (runScheduleRounds (expandScheduleStart s) i.val)
  packing : ScheduleDisjoint (expandScheduleStart s)

structure ExpandBodyProgress (base : Val) (s out : Cpu) (key : AES128Key) : Prop where
  values : ∀ r : Fin 11, encryptReadPlanes out (expandOutputSlot s r) = schedulePlanes key r
  stack : out.regs.get .rsp = expandStack s
  pc : out.rip = expandPC base 0x161
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  outside : ∀ p, OutsideExpandWork s p → out.mem.read p = (pushedMemory s 6).read p

private theorem expand_relative_address (s : Cpu) (offset : Nat) :
    (expandStack s - 360#64) + BitVec.ofNat 64 (360 + offset) = expandStack s + BitVec.ofNat 64 offset := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact congrArg (· + BitVec.ofNat 64 offset) (BitVec.sub_add_cancel _ _)

private theorem raw_work_frame (s started : Cpu) (sp : started.regs.get .rsp = expandStack s) (p : Val)
    (away : OutsideExpandWork s p) : OutsideRawExpansion started p := by
  have raw : 176 ≤ (p - started.regs.get .rsp).toNat := by
    have top := expand_relative_address s 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at top
    rw [sp, ← top]
    exact region_store_delta _ _ _ _ _ (by decide) away.stack
  have temporary : 64 ≤ (p - subWordBuffer started).toNat := by
    unfold subWordBuffer
    rw [sp, ← expand_relative_address s 176]
    exact region_store_delta _ _ _ _ _ (by decide) away.stack
  exact ⟨⟨temporary, by rw [sp]; exact Nat.le_trans (by decide) away.stack⟩, raw⟩

private theorem copied_work_frame (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = expandPC base 0)
    (p : Val) (away : OutsideExpandWork s p) : (expandPrepare s).mem.read p = (pushedMemory s 6).read p := by
  obtain ⟨_, _, _, _, _, memory, _, _⟩ := expand_prepare_effect base s live pc
  have low : 8 ≤ (p - expandStack s).toNat := by
    have top := expand_relative_address s 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at top
    rw [← top]
    exact region_store_delta _ _ _ _ _ (by decide) away.stack
  have high : 8 ≤ (p - (expandStack s + 8#64)).toNat := by
    rw [← expand_relative_address s 8]
    exact region_store_delta _ _ _ _ _ (by decide) away.stack
  rw [memory]
  exact (store64_outside _ _ _ _ high).trans (store64_outside _ _ _ _ low)

attribute [local irreducible] runRawExpansion runScheduleRounds expandPrepare

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem expand_after_raw (base : Val) (s prepared raw : Cpu) (key : AES128Key)
    (argument : prepared.regs.get .rbp = s.regs.get .rsi) (entryStack : prepared.regs.get .rsp = expandStack s)
    (expansion : RawExpansionProgress base prepared raw key 40)
    (rounds : ∀ i : Fin 11, ScheduleRoundAccess base (runScheduleRounds (step scheduleIndexReset raw) i.val))
    (packing : ScheduleDisjoint (step scheduleIndexReset raw))
    (entryFrame : ∀ p, OutsideExpandWork s p → prepared.mem.read p = (pushedMemory s 6).read p) :
    ExpandBodyProgress base s (runScheduleRounds (step scheduleIndexReset raw) 11) key := by
  let start := step scheduleIndexReset raw
  have rawStack : raw.regs.get .rsp = expandStack s := expansion.stack.trans entryStack
  have rawSchedule : raw.regs.get .rbp = s.regs.get .rsi := expansion.schedule.trans argument
  obtain ⟨regs, memory, resetPC, resetLive⟩ := schedule_reset_effect raw expansion.running
  have readyMem : start.mem = raw.mem := memory
  have placement : start.rip = expandPC base 0x113 := by
    change (step scheduleIndexReset raw).rip = _
    rw [resetPC, show raw.rip = expandPC base 0x110 from expansion.pc, expandPC, expandPC, BitVec.add_assoc]
    rfl
  have startCount : start.regs.get .r12 = 0#64 := by
    change (step scheduleIndexReset raw).regs.get .r12 = _
    rw [regs, Regs.get_set_same]
  have kept (r : GPR) (h : r ≠ .r12) : start.regs.get r = raw.regs.get r := by
    change (step scheduleIndexReset raw).regs.get r = _
    rw [regs, Regs.get_set_ne _ _ _ _ h.symm]
  have startStack : start.regs.get .rsp = expandStack s := (kept _ (by decide)).trans rawStack
  have startSchedule : start.regs.get .rbp = s.regs.get .rsi := (kept _ (by decide)).trans rawSchedule
  have words (i : Fin 44) : rawWord start i.val = (expandWords key).getD i.val 0 := by
    have stable : rawWord start i.val = rawWord raw i.val := by
      unfold rawWord rawWordAddress
      rw [readyMem, kept .rsp (by decide)]
    exact stable.trans (expansion.words i i.isLt)
  have loop := schedule_loop_effect base start 11 (by decide) placement resetLive startCount rounds packing
  generalize shape : runScheduleRounds start 11 = out at loop ⊢
  refine ⟨?_, loop.stack.trans startStack, loop.pc, loop.live, loop.status (by decide), ?_⟩
  · intro r
    have address : scheduleAddress start r = expandOutputSlot s r := by
      unfold scheduleAddress expandOutputSlot
      rw [startSchedule]
    have lanes : encryptReadPlanes out (scheduleAddress start r) = bitslice (scheduleSource start r) := by
      rw [show encryptReadPlanes out (scheduleAddress start r) = _ from loop.values r, if_pos r.isLt]
    exact (congrArg (encryptReadPlanes out) address.symm).trans
      (lanes.trans (congrArg bitslice (schedule_source_ref start key words r)))
  · intro p away
    have geometry : OutsideSchedule start p := by
      constructor
      · rw [startSchedule]
        exact away.schedule
      · have nested : expandStack s - 40#64 = (expandStack s - 360#64) + BitVec.ofNat 64 320 := by
          simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rw [startStack, nested]
        exact region_store_delta _ _ _ _ _ (by decide) away.stack
    have preserved : raw.mem.read p = prepared.mem.read p :=
      expansion.exterior p (raw_work_frame s prepared entryStack p away)
    exact (loop.outside p geometry).trans ((congrArg (fun m : Mem => m.read p) readyMem).trans
      (preserved.trans (entryFrame p away)))

theorem expand_body_effect (base : Val) (s : Cpu) (key : AES128Key) (live : s.ms = none) (pc : s.rip = expandPC base 0)
    (access : ExpandBodyAccess base s)
    (encoded : ∀ i : Fin 16, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec) :
    ExpandBodyProgress base s (executeExpandBody s) key := by
  let prepared := expandPrepare s
  obtain ⟨_, argument, index, _, entryStack, _, entryPC, entryLive⟩ := expand_prepare_effect base s live pc
  have expansion := raw_expansion_effect base prepared key 40 (by decide) entryPC entryLive index
    (expand_prepared_words base s key live pc access.input encoded) access.constants access.raw
  exact expand_after_raw base s prepared (expandedWords s) key argument entryStack expansion access.rounds access.packing
    (fun p away => copied_work_frame base s live pc p away)

end Crypto.AES128CTR.X86_64
