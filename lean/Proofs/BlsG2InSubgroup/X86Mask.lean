import Proofs.BlsG2InSubgroup.X86Collect
import Proofs.ModularAdd.X86Subtract
import Proofs.BlsG2InSubgroup.Flag
import Proofs.Poly1305.X86AeadEffects

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2InSubgroup.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsG2InSubgroupImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
variable {k : Callee}

open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

variable {c d : Resources base} {i j : Slot} {r : Region} {n : Site}

open Crypto.X86_64 (byteView_write64 byteView_read64)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution entered_caller_state callerStack)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG1Add.ARM64 (word_store_outside)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)

open Crypto.BlsG1Add.Standard.X86_64 (clear_register)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)


open Crypto.Poly1305.X86_64 (loadWord load_word_effect data_grants_append execute_append)
open Crypto.BlsG2Mul.Standard.X86_64 (parent_trace_append observes_eq)
open Crypto.ARM64.Imported (DataAccess)


open Crypto.P256.ModAdd (subWord)
open Crypto.P256.ModAdd.X86_64 (step_sbb_operand)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def compare : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 1#64),4⟩
def maskInstr : Instr := ⟨.bin .sbb .q (.reg .rax) (.reg .rax),3⟩
def lowBit : Instr := ⟨.bin .and .q (.reg .rax) (.imm 1#64),4⟩
def saveBit := saveWord .r13 0#64 .rax 4
private theorem sbb_self (value : Val) (borrow : Bool) :
    (subWord value value borrow).1 = (if borrow then -1 else 0#64) := by
  cases borrow <;> simp [subWord, Crypto.Poly1305.addWord_result, BitVec.not_eq_neg_add,
    BitVec.add_assoc]
  · rw [BitVec.sub_add_cancel, BitVec.add_neg_eq_sub, BitVec.sub_self]
  · rw [BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
    have cancel : value + -value = 0#64 := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self]
    rw [cancel, BitVec.zero_add]
    rfl

def masked (s : Cpu) : Cpu :=
  let value := s.regs.get .rax
  { s with
    regs := s.regs.set .rax (if s.flags.cf then -1 else 0#64)
    flags := Flags.sbb .q value value s.flags.cf s.flags
    rip := s.rip + 3#64 }

theorem mask_effect (s : Cpu) (live : s.ms = none) : step maskInstr s = masked s := by
  rw [maskInstr, step_sbb_operand _ _ _ _ live (by decide)]
  simp [masked, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, sbb_self]


theorem compare_effect (s : Cpu) (live : s.ms = none) :
    step compare s = {s with flags := Flags.sub .q (s.regs.get .rax) 1 s.flags, rip := s.rip + 4#64} := by
  simp [compare,step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,wellFormed2,Operand.isMem]

theorem carry (v : Val) (f : Flags) : (Flags.sub .q v 1#64 f).cf = (v == 0#64) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,← BitVec.toNat_inj]
  simp [Flags.sub,Flags.subCF,Value.uval]

theorem bit_effect (s : Cpu) (live : s.ms = none) :
    step lowBit s =
      let x := s.regs.get .rax &&& 1#64
      let (af, after) := s.undefBit
      ((after.setFlags (Flags.logic .q x af s.flags)).setReg .q .rax x).setRip (s.rip + 4#64) := by
  simp [lowBit,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.getReg]

def selectBit := [compare,maskInstr,lowBit]
theorem selected (s : Cpu) (live : s.ms = none) :
    Scanned s (execute selectBit s) (bit (s.regs.get .rax == 0#64)) (s.rip+11#64) := by
  have h (b : Bool) : (if b then 18446744073709551615#64 else 0#64) &&& 1#64 = bit b := by cases b <;> decide
  change Scanned _ (step lowBit (step maskInstr (step compare s))) _ _
  rw [compare_effect _ live,mask_effect _ (by exact live),bit_effect _ (by exact live)]
  constructor <;>
    simp (config := {decide := true}) [masked,Cpu.undefBit,Cpu.setFlags,Cpu.setReg,Cpu.setRip,
      Regs.get_set_ne,Regs.get_set_same,carry,Value.writeView_q,BitVec.add_assoc,live]
  simpa only [beq_iff_eq] using h (s.regs.get .rax == 0#64)

theorem save_events (s : Cpu) :
    localAccesses s saveBit = some [⟨true,s.regs.get .r13,8⟩] := by
  simp [saveBit,saveWord,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    dataAccesses,operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes]

structure Published (s t : Cpu) (w pc : Val) : Prop where
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : byteView t.mem = (byteView s.mem).write64 (s.regs.get .r13) w
  pcEq : t.rip = pc
  status : t.regs.get .rax = 0#64

def tailEvents (pc dst : Val) : Trace :=
  [(pc,compare,[]),(pc+4#64,maskInstr,[]),(pc+7#64,lowBit,[]),
   (pc+11#64,saveBit,[⟨true,dst,8⟩]),(pc+15#64,clear,[])]

theorem publish (s : Cpu) (live : s.ms = none) :
    Published s (execute storeFlag s) (bit (s.regs.get .rax == 0#64)) (s.rip+17#64) ∧
    parentTrace storeFlag s = tailEvents s.rip (s.regs.get .r13) := by
  have x := selected s live
  rw [show storeFlag = selectBit ++ [saveBit,clear] from rfl,execute_append,parent_trace_append]
  constructor
  · change Published _ (step clear (step saveBit (execute selectBit s))) _ _
    rw [saveBit,save_word_effect _ _ _ _ _ x.live,clear,clear_register _ _ (by exact x.live)]
    constructor <;> simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne,
      x.live,x.sp,x.mem,x.value,x.flag,x.rip,BitVec.add_assoc,byteView_write64]
  · have tr : parentTrace selectBit s =
        [(s.rip,compare,[]),(s.rip+4#64,maskInstr,[]),(s.rip+7#64,lowBit,[])] := by
      simp only [selectBit,parentTrace,observes_eq,compare_effect s live]
      rw [mask_effect _ (by exact live)]
      simp only [masked,BitVec.add_assoc]
      rfl
    rw [tr]
    simp only [parentTrace,observes_eq,save_events,x.rip,x.flag]
    rw [saveBit,save_word_effect _ _ _ _ _ x.live]
    simp only [x.rip,BitVec.add_assoc]
    rfl

#print axioms publish
end Crypto.BlsG2InSubgroup.X86_64
