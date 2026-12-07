import Proofs.P256PointLoad.X86Range
import Proofs.P256PointLoad.ARMFinish

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.ARM64 (differenceMask mask_zero)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def scanWord (reg : GPR) (offset : Val) : Instr :=
  ⟨.mov .q (.reg reg) (.mem (fromReg .rsp offset)), 5⟩

def xorCoordinate (reg : GPR) (offset : Val) (width : Nat) : Instr :=
  ⟨.bin .xor .q (.reg reg) (.mem (fromReg .rsp offset)), width⟩

def join (dst src : GPR) : Instr := ⟨.bin .or .q (.reg dst) (.reg src), 3⟩

def compareOutput : List Instr :=
  [scanWord .r8 96, scanWord .r9 104, scanWord .r10 112, scanWord .r11 120,
   xorCoordinate .r8 0 4, xorCoordinate .r9 8 5, xorCoordinate .r10 16 5, xorCoordinate .r11 24 5,
   join .r8 .r9, join .r10 .r11, join .r8 .r10, errorStatus]

def compareResult : Instr := ⟨.jcc .ne 5#64, 2⟩
def successStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩

theorem finish_decoded :
    (PointLoadImage.X86_64.instructions.drop 110 |>.take 12).mapM decodeChunk = some compareOutput ∧
    atOffset 0x1e7 = some compareResult ∧ atOffset 0x1e9 = some successStatus := by decide +kernel

def slotWords (s : Cpu) (offset : Val) : Words :=
  let p := s.regs.get .rsp + offset
  ⟨s.mem.readSize .q p, s.mem.readSize .q (p + 8#64),
   s.mem.readSize .q (p + 16#64), s.mem.readSize .q (p + 24#64)⟩

structure OutputScan (s t : Cpu) : Prop where
  mask : t.regs.get .r8 = differenceMask (slotWords s 96) (slotWords s 0)
  accepts : t.flags.zf = true ↔ slotWords s 96 = slotWords s 0
  status : t.regs.get .rax = 5#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip + 53#64
  running : t.ms = none

def assign (s : Cpu) (dst : GPR) (value : Val) (len : Nat) : Cpu :=
  { s with regs := s.regs.set dst value, rip := s.rip + BitVec.ofNat 64 len }

def assignLogic (s : Cpu) (dst : GPR) (value : Val) (len : Nat) : Cpu :=
  { assign s dst value len with
    flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 1 } }

def loadState (s : Cpu) (dst : GPR) (off : Val) : Cpu :=
  assign s dst (s.mem.readSize .q (s.regs.get .rsp + off)) 5

def xorState (s : Cpu) (dst : GPR) (off : Val) (len : Nat) : Cpu :=
  assignLogic s dst (s.regs.get dst ^^^ s.mem.readSize .q (s.regs.get .rsp + off)) len

def joinState (s : Cpu) (dst src : GPR) : Cpu :=
  assignLogic s dst (s.regs.get dst ||| s.regs.get src) 3

theorem load_step (s : Cpu) (dst : GPR) (off : Val) (live : s.ms = none) :
    step (scanWord dst off) s = loadState s dst off := by
  rw [scanWord, step_mov_reg_mem .q dst _ live rfl]
  simp [loadState, assign, Value.writeView_q, fromReg, Ea.addr, Ea.offset]

theorem xor_step (s : Cpu) (dst : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    step (xorCoordinate dst off len) s = xorState s dst off len := by
  rw [xorCoordinate, step_xor_reg_op .q dst false (.mem (fromReg .rsp off)) live rfl]
  simp [xorState, assignLogic, assign, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
    Ea.addr, Ea.offset, fromReg, Value.writeView_q, Value.trunc_q]

theorem join_step (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (join dst src) s = joinState s dst src := by
  rw [join, step_or_reg_op .q dst false (.reg src) live rfl]
  simp [joinState, assignLogic, assign, Cpu.readOperand, Cpu.getReg, Value.writeView_q, Value.trunc_q]

theorem error_step (s : Cpu) (live : s.ms = none) :
    step errorStatus s = assign s .rax 5#64 5 := by
  simp [assign, errorStatus, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip,
    Value.writeView, Value.trunc, show Size.d.mask = 0xffffffff#64 from rfl]

private def scanState (s : Cpu) : Cpu :=
  let loaded := loadState (loadState (loadState (loadState s .r8 96) .r9 104) .r10 112) .r11 120
  let mixed := xorState (xorState (xorState (xorState loaded .r8 0 4) .r9 8 5) .r10 16 5) .r11 24 5
  let merged := joinState (joinState (joinState mixed .r8 .r9) .r10 .r11) .r8 .r10
  assign merged .rax 5#64 5

private theorem scan_symbolic (s : Cpu) (live : s.ms = none) : execute compareOutput s = scanState s := by
  simp only [compareOutput, execute, List.foldl_cons, List.foldl_nil]
  simp only [load_step, xor_step, join_step, error_step, show ∀ a r k, (loadState a r k).ms = a.ms from fun _ _ _ => rfl,
    show ∀ a r k n, (xorState a r k n).ms = a.ms from fun _ _ _ _ => rfl,
    show ∀ a r q, (joinState a r q).ms = a.ms from fun _ _ _ => rfl, live, scanState]

theorem scan_effect (s : Cpu) (live : s.ms = none) : OutputScan s (execute compareOutput s) := by
  rw [scan_symbolic s live]
  have maskEquiv := mask_zero (slotWords s 96) (slotWords s 0)
  constructor <;> simp (config := {decide := true}) only [scanState, loadState, xorState, joinState, assign,
    assignLogic, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne,
    slotWords, differenceMask, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd, beq_iff_eq, live]
  all_goals first | rfl | simpa only [slotWords, differenceMask, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using maskEquiv


def selectOutcome (s : Cpu) : Cpu :=
  let next := step compareResult s
  if s.flags.zf then step successStatus next else next

structure CurveOutcome (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 7#64
  code : t.regs.get .rax = if s.flags.zf then 0#64 else s.regs.get .rax
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  running : t.ms = none

theorem outcome_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 7#64) = true) :
    CurveOutcome s (selectOutcome s) := by
  have branch : step compareResult s = s.setRip (s.rip + if s.flags.zf then 2#64 else 7#64) := by
    unfold compareResult
    rw [step_jcc _ _ (by exact live) (fun _ => by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target)]
    cases flags : s.flags.zf <;> simp [Cc.eval, flags, Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd]
  unfold selectOutcome
  rw [branch]
  cases flags : s.flags.zf <;>
    constructor <;> simp [flags, successStatus, step, Cpu.setRip, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc,
      Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd]

theorem scan_keeps (s : Cpu) (live : s.ms = none) (r : GPR)
    (saved : r = .rbp ∨ r = .rbx ∨ r = .r15) :
    (execute compareOutput s).regs.get r = s.regs.get r := by
  rw [scan_symbolic s live]
  rcases saved with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [scanState, loadState, xorState, joinState, assign, assignLogic, Regs.get_set_ne]

theorem outcome_keeps (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 7#64) = true) (r : GPR) (saved : r = .rbp ∨ r = .rbx ∨ r = .r15) :
    (selectOutcome s).regs.get r = s.regs.get r := by
  have branch : step compareResult s = s.setRip (s.rip + if s.flags.zf then 2#64 else 7#64) := by
    unfold compareResult
    rw [step_jcc _ _ live (fun _ => by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target)]
    cases flags : s.flags.zf <;> simp [Cc.eval, flags, Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd]
  unfold selectOutcome
  rw [branch]
  rcases saved with rfl | rfl | rfl <;> cases flags : s.flags.zf <;>
    simp (config := {decide := true}) [flags, successStatus, step, Cpu.setRip, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Value.writeView,
      Value.trunc, Regs.get_set_ne]

end Crypto.P256.PointLoad.X86_64
