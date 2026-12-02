import Proofs.AES128CTR.X86CounterIO
import Proofs.AES128CTR.X86EncryptPrepare

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Reference (CTRIncrement)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter callerStack caller_enter_execution entered_caller_state move move_effect DataPermitted)
open Crypto.HMACSHA256.X86_64 (returnCode pushedMemory store64_outside)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

def ctrXorPC (base : Val) (offset : Nat) : Val :=
  base + BitVec.ofNat 64 (ctrXorOffset + offset)

def ctrXorStack (s : Cpu) : Val := callerStack s 72#64
def ctrModeAddress (s : Cpu) : Val := s.regs.get .rsp + 64#64

def ctrModeWord : CTRIncrement → Val
  | .full => 0#64
  | .low32 => 1#64

def saveCtrMode : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 64#64}) (.reg .r9), 5⟩

def ctrXorArguments : List Instr :=
  [move .rbx .rdi, move .rbp .rdx, move .r12 .rcx, move .r13 .r8, saveCtrMode]

def ctrXorEnter (s : Cpu) : Cpu := execute (callerEnter 72#64 4) s
def ctrXorPrepared (s : Cpu) : Cpu := execute ctrXorArguments (ctrXorEnter s)
def ctrXorStart (s : Cpu) : Cpu := execute loadCounterCode (ctrXorPrepared s)

theorem ctr_xor_frame_bound :
    (ctrXorInstructions.take 7).mapM decodeChunk = some (callerEnter 72#64 4) ∧
    ((ctrXorInstructions.drop 7).take 5).mapM decodeChunk = some ctrXorArguments ∧
    (ctrXorInstructions.drop 66).mapM decodeChunk = some (returnCode 72#64 4) := by
  decide +kernel

private theorem save_ctr_mode_effect (s : Cpu) (live : s.ms = none) :
    step saveCtrMode s =
      {s with mem := s.mem.writeSize .q (ctrModeAddress s) (s.regs.get .r9), rip := s.rip + 5#64} := by
  rw [saveCtrMode, step_mov_mem_reg _ _ _ live rfl]
  simp [ctrModeAddress, Cpu.getReg, Ea.addr, Ea.offset, Value.trunc_q, BitVec.add_comm]

theorem ctr_xor_arguments_effect (s : Cpu) (live : s.ms = none) :
    let out := execute ctrXorArguments s
    out.regs = (((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rdx)).set .r12 (s.regs.get .rcx)).set .r13 (s.regs.get .r8) ∧
    out.mem = s.mem.writeSize .q (ctrModeAddress s) (s.regs.get .r9) ∧
    out.rip = s.rip + 17#64 ∧ out.ms = none := by
  simp only [ctrXorArguments, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rdx (by exact live),
    move_effect _ .r12 .rcx (by exact live), move_effect _ .r13 .r8 (by exact live),
    save_ctr_mode_effect _ (by exact live)]
  simp (config := {decide := true}) [ctrModeAddress, Regs.get_set_ne, BitVec.add_assoc, live]

structure CtrCounterRead (s : Cpu) : Prop where
  save : ∀ i : Fin 16, 48 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i.val - Crypto.HMACSHA256.X86_64.savedBase s).toNat
  mode : ∀ i : Fin 16, 8 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i.val - (ctrXorStack s + 64#64)).toNat

structure CtrXorEntryResult (base : Val) (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = ctrXorStack s
  schedule : out.regs.get .rbx = s.regs.get .rdi
  source : out.regs.get .rbp = s.regs.get .rdx
  target : out.regs.get .r12 = s.regs.get .rcx
  count : out.regs.get .r13 = s.regs.get .r8
  counter : counterRegisters out = readCounter (byteView s.mem) (s.regs.get .rsi)
  mode : out.mem.readSize .q (ctrModeAddress out) = s.regs.get .r9
  memory : out.mem = (pushedMemory s 6).writeSize .q (ctrXorStack s + 64#64) (s.regs.get .r9)
  live : out.ms = none
  pc : out.rip = ctrXorPC base 0x2c

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
theorem ctr_xor_entry_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = ctrXorPC base 0)
    (access : CtrCounterRead s) : CtrXorEntryResult base s (ctrXorStart s) := by
  let entered := ctrXorEnter s
  let prepared := ctrXorPrepared s
  let out := ctrXorStart s
  have formula : entered = _ := caller_enter_execution s 72#64 4 live
  obtain ⟨status, cursor, regs, memory⟩ := entered_caller_state s 72#64 4
  have entering : entered.ms = none := (congrArg Cpu.ms formula).trans (status.trans live)
  have entryRegs : entered.regs = s.regs.set .rsp (ctrXorStack s) := (congrArg Cpu.regs formula).trans regs
  have saved : entered.mem = pushedMemory s 6 := (congrArg Cpu.mem formula).trans memory
  have entryPC : entered.rip = s.rip + 14#64 := (congrArg Cpu.rip formula).trans cursor
  obtain ⟨args, mem, position, active⟩ := ctr_xor_arguments_effect entered entering
  obtain ⟨counter, resultMemory, resultPC, resultLive, stack⟩ := load_counter_effect prepared active
  have prepRegs : prepared.regs = ((((s.regs.set .rsp (ctrXorStack s)).set .rbx (s.regs.get .rdi)).set .rbp
      (s.regs.get .rdx)).set .r12 (s.regs.get .rcx)).set .r13 (s.regs.get .r8) := by
    change (execute ctrXorArguments entered).regs = _
    rw [args, entryRegs]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  have prepSP : prepared.regs.get .rsp = ctrXorStack s := by
    rw [prepRegs]
    simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  have prepPtr : prepared.regs.get .rsi = s.regs.get .rsi := by
    rw [prepRegs]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  have prepMem : prepared.mem = (pushedMemory s 6).writeSize .q (ctrXorStack s + 64#64) (s.regs.get .r9) := by
    change (execute ctrXorArguments entered).mem = _
    rw [mem, saved, ctrModeAddress, entryRegs, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.r9)]
  have final (r : GPR) (a : r ≠ .r14) (b : r ≠ .r15) : out.regs.get r = prepared.regs.get r :=
    load_counter_preserved prepared active r a b
  have image : out.mem = (pushedMemory s 6).writeSize .q (ctrXorStack s + 64#64) (s.regs.get .r9) :=
    resultMemory.trans prepMem
  refine ⟨stack.trans prepSP, ?_, ?_, ?_, ?_, ?_, ?_, image, resultLive, ?_⟩
  · rw [final .rbx (by decide) (by decide), prepRegs]
    simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  · rw [final .rbp (by decide) (by decide), prepRegs]
    simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  · rw [final .r12 (by decide) (by decide), prepRegs]
    simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  · rw [final .r13 (by decide) (by decide), prepRegs, Regs.get_set_same]
  · have input (i : Fin 16) : prepared.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) =
        s.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) := by
      rw [prepMem]
      exact (store64_outside _ _ _ _ (access.mode i)).trans (encrypt4_pushes_outside _ _ (access.save i))
    have words (k : Fin 2) :
        (byteView prepared.mem).read64 (s.regs.get .rsi + BitVec.ofNat 64 (8 * k.val)) =
        (byteView s.mem).read64 (s.regs.get .rsi + BitVec.ofNat 64 (8 * k.val)) := by
      rw [← byteView_read64, ← byteView_read64]
      apply Mem.readN_congr _ _ _ 8
      intro j width
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact input ⟨8 * k.val + j, by have := k.isLt; omega⟩
    rw [show counterRegisters out = _ from counter, prepPtr]
    have low : (byteView prepared.mem).read64 (s.regs.get .rsi) = (byteView s.mem).read64 (s.regs.get .rsi) := by
      simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero] using words 0
    have high : (byteView prepared.mem).read64 (s.regs.get .rsi + 8#64) =
        (byteView s.mem).read64 (s.regs.get .rsi + 8#64) := words 1
    rw [readCounter, readCounter, low, high]
  · rw [image, ctrModeAddress, show out.regs.get .rsp = _ from stack.trans prepSP]
    exact readSize_writeSize_q _ _ _
  · change (execute loadCounterCode prepared).rip = _
    rw [resultPC, show prepared.rip = _ from position, entryPC, pc, ctrXorPC, ctrXorPC,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

theorem ctr_xor_arguments_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (slot : DataPermitted a ⟨true, ctrModeAddress s, 8⟩) :
    DataGrants a ctrXorArguments s := by
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨[⟨true, ctrModeAddress s, 8⟩], ?_, ?_⟩, True.intro⟩
  · change ctrAccesses (step (move .r13 .r8) (step (move .r12 .rcx) (step (move .rbp .rdx) (step (move .rbx .rdi) s))))
      saveCtrMode = _
    rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rdx (by exact live),
      move_effect _ .r12 .rcx (by exact live), move_effect _ .r13 .r8 (by exact live)]
    simp (config := {decide := true}) [saveCtrMode, ctrModeAddress, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      dataAccesses, operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne, BitVec.add_comm]
  · intro e hit
    obtain rfl := List.mem_singleton.mp hit
    exact slot

end Crypto.AES128CTR.X86_64
