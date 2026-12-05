import Proofs.KzgFrInverse.X86Prefix
import Proofs.KzgFrInverse.X86MemoryBridge
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsG1Neg (copyRegion)

def savedPowerFrame (s : Cpu) : Cpu := afterPowerFrame (entersPower s)
def baseCopyInput (s : Cpu) : Cpu := inputCursors (savedPowerFrame s)
def baseCopied (s : Cpu) : Cpu := execute copies (baseCopyInput s)
def oneCopyInput (s : Cpu) : Cpu := accumulatorCursors (baseCopied s)
def oneCopied (s : Cpu) : Cpu := insertedLiteral (oneCopyInput s)
def initialized (s : Cpu) : Cpu := step setBitIndex (oneCopied s)

structure SetupPointers (base : Val) (s : Cpu) : Prop where
  entryPC : (entersPower s).rip = powerBase base
  entrySP : (entersPower s).regs.get .rsp = (totalStack s).base + 168#64
  entryLive : (entersPower s).ms = none
  framePC : (savedPowerFrame s).rip = powerBase base + 14#64
  frameSP : (savedPowerFrame s).regs.get .rsp = (accumulatorSlot s).base
  frameLive : (savedPowerFrame s).ms = none
  src : (baseCopyInput s).regs.get .rcx = (inputArea s).base
  dst : (baseCopyInput s).regs.get .rdx = (copySlot s).base
  copiesPC : (baseCopyInput s).rip = powerBase base + 0x1c#64
  copiesLive : (baseCopyInput s).ms = none
  oneSrc : (oneCopyInput s).regs.get .rcx = (linkedOne base).base
  oneDst : (oneCopyInput s).regs.get .rdx = (accumulatorSlot s).base
  onePC : (oneCopyInput s).rip = powerBase base + 0x5f#64
  oneLive : (oneCopyInput s).ms = none
  scanPC : (initialized s).rip = powerBase base + 0x83#64
  scanSP : (initialized s).regs.get .rsp = (accumulatorSlot s).base
  scanDst : (initialized s).regs.get .rbx = (outputArea s).base
  scanExp : (initialized s).regs.get .rbp = (linkedExponent base).base
  scanIndex : (initialized s).regs.get .r12 = 255#64
  scanLive : (initialized s).ms = none

private structure EntryStage (base : Val) (s : Cpu) : Prop where
  epc : (entersPower s).rip = powerBase base
  esp : (entersPower s).regs.get .rsp = (totalStack s).base + 168#64
  live : (entersPower s).ms = none
  fpc : (savedPowerFrame s).rip = powerBase base + 14#64
  fsp : (savedPowerFrame s).regs.get .rsp = (accumulatorSlot s).base
  frameLive : (savedPowerFrame s).ms = none
  source : (entersPower s).regs.get .rsi = s.regs.get .rsi
  destination : (entersPower s).regs.get .rdi = s.regs.get .rdi
  exponent : (entersPower s).regs.get .rdx = (linkedExponent base).base

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Invocation.entry_stage {base : Val} (c : Invocation base) : EntryStage base c.cpu := by
  let s := c.cpu
  let e := entersPower s
  let f := savedPowerFrame s
  have ePC : e.rip = powerBase base := by change (entersPower c.cpu).rip = _; rw [c.enters_effect]
  have eSP : e.regs.get .rsp = (totalStack s).base + 168#64 := by
    change (entersPower c.cpu).regs.get .rsp = _
    rw [c.enters_effect, Regs.get_set_same]
  have eLive : e.ms = none := by change (entersPower c.cpu).ms = _; rw [c.enters_effect]; exact c.live
  have eSrc : e.regs.get .rsi = s.regs.get .rsi := by
    change (entersPower c.cpu).regs.get .rsi = _
    rw [c.enters_effect, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rsi), framed_reg _ _ (by decide)]
  have eDst : e.regs.get .rdi = s.regs.get .rdi := by
    change (entersPower c.cpu).regs.get .rdi = _
    rw [c.enters_effect, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rdi), framed_reg _ _ (by decide)]
  have eExp : e.regs.get .rdx = (linkedExponent base).base := by
    change (entersPower c.cpu).regs.get .rdx = _
    rw [c.enters_effect, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx), Regs.get_set_same]
    rfl
  have fPC : f.rip = powerBase base + 14#64 := (power_frame_pc e).trans (congrArg (· + 14#64) ePC)
  have fSP : f.regs.get .rsp = (accumulatorSlot s).base := by
    change (afterPowerFrame e).regs.get .rsp = _
    rw [power_frame_stack, eSP, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have fLive : f.ms = none := (power_frame_live e).trans eLive
  exact ⟨ePC, eSP, eLive, fPC, fSP, fLive, eSrc, eDst, eExp⟩

private structure BaseCopyStage (base : Val) (s : Cpu) : Prop where
  source : (baseCopyInput s).regs.get .rcx = (inputArea s).base
  target : (baseCopyInput s).regs.get .rdx = (copySlot s).base
  pc : (baseCopyInput s).rip = powerBase base + 0x1c#64
  live : (baseCopyInput s).ms = none
  stack : (baseCopyInput s).regs.get .rsp = (accumulatorSlot s).base
  dest : (baseCopyInput s).regs.get .rbx = (outputArea s).base
  exponent : (baseCopyInput s).regs.get .rbp = (linkedExponent base).base

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem base_copy_stage {base : Val} {s : Cpu} (first : EntryStage base s) :
    BaseCopyStage base s := by
  let e := entersPower s
  let f := savedPowerFrame s
  let u := baseCopyInput s
  have fLive : f.ms = none := first.frameLive
  have fSP : f.regs.get .rsp = (accumulatorSlot s).base := first.fsp
  have fPC : f.rip = powerBase base + 14#64 := first.fpc
  have eSrc : e.regs.get .rsi = s.regs.get .rsi := first.source
  have eDst : e.regs.get .rdi = s.regs.get .rdi := first.destination
  have eExp : e.regs.get .rdx = (linkedExponent base).base := first.exponent
  have uEffect : u = inputCursorState f := input_cursors_effect f fLive
  have us : u.regs.get .rcx = (inputArea s).base := by
    change u.regs.get .rcx = s.regs.get .rsi
    rw [uEffect, inputCursorState, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx), Regs.get_set_same]
    exact (power_frame_regs e .rsi (by decide)).trans eSrc
  have ud : u.regs.get .rdx = (copySlot s).base := by
    change u.regs.get .rdx = _
    rw [uEffect, inputCursorState, Regs.get_set_same, fSP]
    change (totalStack s).base + 48#64 + 32#64 = (totalStack s).base + 80#64
    rw [BitVec.add_assoc]
    rfl
  have up : u.rip = powerBase base + 0x1c#64 := by
    change u.rip = _
    rw [uEffect, input_cursor_pc, fPC, BitVec.add_assoc]
    rfl
  have ul : u.ms = none := (congrArg Cpu.ms uEffect).trans ((input_cursor_live f).trans fLive)
  have ur (reg : GPR) (hx : GPR.rdx ≠ reg) (hc : GPR.rcx ≠ reg) (hb : GPR.rbp ≠ reg) (hd : GPR.rbx ≠ reg) :
      u.regs.get reg = f.regs.get reg := by
    change u.regs.get reg = _
    rw [uEffect, inputCursorState, Regs.get_set_ne _ _ _ _ hx, Regs.get_set_ne _ _ _ _ hc,
      Regs.get_set_ne _ _ _ _ hb, Regs.get_set_ne _ _ _ _ hd]
  refine ⟨us, ud, up, ul, (ur .rsp (by decide) (by decide) (by decide) (by decide)).trans fSP, ?_, ?_⟩
  · change u.regs.get .rbx = s.regs.get .rdi
    rw [uEffect, inputCursorState, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rbx),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbx), Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ .rbx), Regs.get_set_same]
    exact (power_frame_regs e .rdi (by decide)).trans eDst
  · change u.regs.get .rbp = _
    rw [uEffect, inputCursorState, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rbp),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbp), Regs.get_set_same]
    exact (power_frame_regs e .rdx (by decide)).trans eExp

private structure OneCopyStage (base : Val) (s : Cpu) : Prop where
  source : (oneCopyInput s).regs.get .rcx = (linkedOne base).base
  target : (oneCopyInput s).regs.get .rdx = (accumulatorSlot s).base
  pc : (oneCopyInput s).rip = powerBase base + 0x5f#64
  live : (oneCopyInput s).ms = none
  stack : (oneCopyInput s).regs.get .rsp = (accumulatorSlot s).base
  dest : (oneCopyInput s).regs.get .rbx = (outputArea s).base
  exponent : (oneCopyInput s).regs.get .rbp = (linkedExponent base).base

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem one_copy_stage {base : Val} {s : Cpu} (first : BaseCopyStage base s) :
    OneCopyStage base s := by
  let u := baseCopyInput s
  let v := baseCopied s
  let w := oneCopyInput s
  have up : u.rip = powerBase base + 0x1c#64 := first.pc
  have copied : Crypto.BlsG1Neg.X86_64.CopyOutcome 4 u v := copy_effect u first.live
  have vPC : v.rip = powerBase base + 0x54#64 := by
    change v.rip = _
    rw [copied.pc, up, BitVec.add_assoc]
    rfl
  have wEffect : w = accumulatorCursorState v (linkedOne base).base (powerBase base + 0x5f#64) := accumulator_cursors_effect v copied.live vPC
  have wsrc : w.regs.get .rcx = (linkedOne base).base := by
    change w.regs.get .rcx = _
    rw [wEffect, accumulatorCursorState, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx), Regs.get_set_same]
  have vsp : v.regs.get .rsp = (accumulatorSlot s).base :=
    (copied.kept .rsp (by decide) (by decide) (by decide)).trans
      first.stack
  have wdst : w.regs.get .rdx = (accumulatorSlot s).base := by
    change w.regs.get .rdx = _
    rw [wEffect, accumulatorCursorState, Regs.get_set_same]
    exact vsp
  have wpc : w.rip = powerBase base + 0x5f#64 :=
    (congrArg Cpu.rip wEffect).trans (accumulator_cursor_pc v _ _)
  have wl : w.ms = none := (congrArg Cpu.ms wEffect).trans ((accumulator_cursor_live v (linkedOne base).base (powerBase base + 0x5f#64)).trans copied.live)
  have wr (reg : GPR) (hd : GPR.rdx ≠ reg) (hc : GPR.rcx ≠ reg) :
      w.regs.get reg = v.regs.get reg := by
    change w.regs.get reg = _
    rw [wEffect, accumulatorCursorState, Regs.get_set_ne _ _ _ _ hd, Regs.get_set_ne _ _ _ _ hc]
  refine ⟨wsrc, wdst, wpc, wl, (wr .rsp (by decide) (by decide)).trans vsp, ?_, ?_⟩
  · exact (wr .rbx (by decide) (by decide)).trans ((copied.kept .rbx (by decide) (by decide) (by decide)).trans first.dest)
  · exact (wr .rbp (by decide) (by decide)).trans ((copied.kept .rbp (by decide) (by decide) (by decide)).trans first.exponent)

private structure FinalSetup (base : Val) (s : Cpu) : Prop where
  pc : (initialized s).rip = powerBase base + 0x83#64
  stack : (initialized s).regs.get .rsp = (accumulatorSlot s).base
  dest : (initialized s).regs.get .rbx = (outputArea s).base
  exponent : (initialized s).regs.get .rbp = (linkedExponent base).base
  index : (initialized s).regs.get .r12 = 255#64
  live : (initialized s).ms = none

private def indexReady (s : Cpu) : Cpu := step setBitIndex (insertedLiteral s)

theorem index_instruction_memory (s : Cpu) (live : s.ms = none) :
    (step setBitIndex s).mem = s.mem := by
  rw [set_bit_index_effect s live]

private theorem index_instruction (s : Cpu) (live : s.ms = none) :
    (step setBitIndex s).rip = s.rip + 6#64 ∧ (step setBitIndex s).regs.get .r12 = 255#64 ∧
    (step setBitIndex s).ms = none ∧
    ∀ r : GPR, GPR.r12 ≠ r → (step setBitIndex s).regs.get r = s.regs.get r := by
  rw [set_bit_index_effect s live]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (s.regs.set .r12 255#64).get .r12 = 255#64
    exact Regs.get_set_same s.regs .r12 255#64
  · change s.ms = none
    exact live
  · intro r outside
    change (s.regs.set .r12 255#64).get r = s.regs.get r
    exact Regs.get_set_ne s.regs .r12 r 255#64 outside

private theorem index_ready_regs (s : Cpu) (live : s.ms = none) :
    (indexReady s).rip = s.rip + 36#64 ∧ (indexReady s).regs.get .r12 = 255#64 ∧
    (indexReady s).ms = none ∧
    ∀ r : GPR, GPR.r12 ≠ r → GPR.rax ≠ r → (indexReady s).regs.get r = s.regs.get r := by
  obtain ⟨pc, index, active, keep⟩ := index_instruction (insertedLiteral s) ((inserted_live s).trans live)
  refine ⟨?_, index, active, fun r ri ra => (keep r ri).trans (inserted_regs s r ra)⟩
  have timing : (insertedLiteral s).rip + 6#64 = s.rip + 36#64 := by
    rw [inserted_pc, BitVec.add_assoc]
    rfl
  exact pc.trans timing

private theorem last_setup_stage {base : Val} {s : Cpu} (first : OneCopyStage base s) : FinalSetup base s := by
  let w := oneCopyInput s
  obtain ⟨pc, index, live, keeps⟩ := index_ready_regs w first.live
  have atScan : (indexReady w).rip = powerBase base + 0x83#64 := by
    rw [pc, first.pc, BitVec.add_assoc]
    rfl
  exact ⟨atScan, (keeps .rsp (by decide) (by decide)).trans first.stack,
    (keeps .rbx (by decide) (by decide)).trans first.dest, (keeps .rbp (by decide) (by decide)).trans first.exponent,
    index, live⟩

theorem Invocation.setup_pointers {base : Val} (c : Invocation base) : SetupPointers base c.cpu := by
  have frame := c.entry_stage
  have copy := base_copy_stage frame
  have one := one_copy_stage copy
  have last := last_setup_stage one
  exact ⟨frame.epc, frame.esp, frame.live, frame.fpc, frame.fsp, frame.frameLive,
    copy.source, copy.target, copy.pc, copy.live, one.source, one.target, one.pc, one.live,
    last.pc, last.stack, last.dest, last.exponent, last.index, last.live⟩

end Crypto.Kzg.FrInverse.X86_64
