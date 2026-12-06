import Proofs.AES128GCMAD.RISCVEntryReplay
import Proofs.AES128GCMAD.RISCVAesResources

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack wrapperSavedMemory wrapperInputCount wrapperOutputCapacity)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

theorem WrapperArguments.kept {s before after : CPU} (old : WrapperArguments s before)
    (keep : ∀ r : Reg, r ∈ ([9#5, 18#5, 19#5, 20#5, 21#5] : List Reg) → after.reg r = before.reg r) :
    WrapperArguments s after :=
  ⟨(keep _ (by simp)).trans old.key, (keep _ (by simp)).trans old.nonce, (keep _ (by simp)).trans old.sealed,
    (keep _ (by simp)).trans old.associated, (keep _ (by simp)).trans old.output⟩

structure WorkRegisters {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  arguments : WrapperArguments call.cpu s
  count : (s.reg 22#5).toNat = call.sealed.bytes.size - 16

structure ReadyForAuth {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  pc : s.pc = wrapperPC base 0x66
  stack : s.reg 2#5 = wrapperStack call.cpu
  memory : s.mem = wrapperSavedMemory call.cpu
  work : WorkRegisters call s

def afterTagLength (s : CPU) : CPU := sealedGuard (readSealed s)
def afterOutputHeader (s : CPU) : CPU := runDecoded readCapacityArgs (afterTagLength s)
def afterGuards (s : CPU) : CPU := capacityGuard (afterOutputHeader s)

private theorem output_header_effect (s : CPU) :
    runDecoded readCapacityArgs s = (((s.advance 8).put 10#5 1#64).put
      5#5 (s.mem.read64 (s.reg 21#5))).put 6#5 24#64 := by
  simp (config := {decide := true}) [readCapacityArgs, entryInstruction, runDecoded, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc,
    show s.reg 0#5 = 0#64 from rfl]
  simp [Crypto.RISCV64.CPU.reg]

private theorem output_header_grants (s : CPU) (capacity : (Access.read (s.reg 21#5) .double).permitted s.mem = true) :
    DataGrants readCapacityArgs s := by
  simp (config := {decide := true}) [readCapacityArgs, entryInstruction, DataGrants, Op.step, Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.Width.load, show s.reg 0#5 = 0#64 from rfl, capacity]

def sealedEvents (s : CPU) : List (List Access) :=
  (observations entryCode s ++ observations [checkSealed] (readSealed s)) ++
    observations [subtractTag] (checkSealed.step (readSealed s))

def capacityEvents (s : CPU) : List (List Access) :=
  sealedEvents s ++ observations readCapacityArgs (afterTagLength s)

def guardEvents (s : CPU) : List (List Access) :=
  capacityEvents s ++ (observations [checkCapacity] (afterOutputHeader s) ++
    observations [subtractHeader, checkCount] (checkCapacity.step (afterOutputHeader s)))

structure TaggedHeader {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  pc : s.pc = wrapperPC base 0x52
  stack : s.reg 2#5 = wrapperStack call.cpu
  mem : s.mem = wrapperSavedMemory call.cpu
  work : WorkRegisters call s

structure CapacityHeader {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  pc : s.pc = wrapperPC base 0x5a
  stack : s.reg 2#5 = wrapperStack call.cpu
  mem : s.mem = wrapperSavedMemory call.cpu
  value : s.reg 5#5 = wrapperOutputCapacity call.cpu
  minimum : s.reg 6#5 = 24#64
  work : WorkRegisters call s

private theorem run_single (op : Op) (s : CPU) : runDecoded [op] s = op.step s := rfl

private theorem reg_kept (s : CPU) (dst r : Reg) (value : Addr) (different : r ≠ dst) :
    (s.put dst value).reg r = s.reg r := by
  rw [Crypto.RISCV64.reg_put, if_neg different]
  by_cases zero : r = 0
  · rw [if_pos zero, zero, Crypto.RISCV64.reg_zero]
  · rw [if_neg zero]

theorem output_header_status (s : CPU) : (runDecoded readCapacityArgs s).reg 10#5 = 1#64 := by
  rw [output_header_effect, reg_kept _ _ _ _ (by decide), reg_kept _ _ _ _ (by decide),
    Crypto.RISCV64.reg_put, if_neg (by decide), if_pos rfl]

attribute [local irreducible] runDecoded

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2600000 in
private theorem seal_header_native_at {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    {s : CPU} (start : Serial base call.cpu (observations entryCode call.cpu) s) (header : SealedHeader call s) :
    Serial base call.cpu ((observations entryCode call.cpu ++ observations [checkSealed] s) ++
        observations [subtractTag] (checkSealed.step s)) (sealedGuard s) ∧ TaggedHeader call (sealedGuard s) := by
  let tagged := sealedGuard s
  have sourceCount : (s.reg 22#5).toNat = call.sealed.bytes.size := by rw [header.count, input_count call]
  have branchTag : checkSealed.step s = s.advance 4 := by
    rw [checkSealed, branch_step, header.tag, sourceCount]
    exact if_neg (Nat.not_lt.mpr hasTag)
  have subEntry : (checkSealed.step s).pc = wrapperPC base 0x4e := by
    rw [branchTag, Crypto.RISCV64.pc_advance, header.pc, wrapper_pc_plus]
  have b := wrapper_fragment_data frame_code_bound.2.1 header.pc (start.keeps_wrapper call) call.aligned
    (start.keeps_placement call.wrapperPlacement) (call.permissions.preserved start.keeps_permission) call.ram
    (show DataGrants [checkSealed] s from ⟨rfl, trivial⟩)
  rw [run_single] at b
  have first : Serial base call.cpu _ (checkSealed.step s) := start.append b
  have sub := wrapper_fragment_data frame_code_bound.2.2.1 subEntry (first.keeps_wrapper call) call.aligned
    (first.keeps_placement call.wrapperPlacement) (call.permissions.preserved first.keeps_permission) call.ram
    (show DataGrants [subtractTag] (checkSealed.step s) from ⟨rfl, trivial⟩)
  rw [run_single] at sub
  have tagShape : tagged = subtractTag.step (checkSealed.step s) := by
    change sealedGuard s = _
    rw [sealedGuard, if_pos (by simp only [branchTag, Crypto.RISCV64.pc_advance])]
  have throughTag : Serial base call.cpu ((observations entryCode call.cpu ++ observations [checkSealed] s) ++
      observations [subtractTag] (checkSealed.step s)) tagged := by
    rw [tagShape]
    exact first.append sub
  have taggedEffect : tagged = (s.advance 8).put 22#5 (s.reg 22#5 - 16#64) := by
    exact (sealed_guard_effect s header.tag).trans (if_neg (by rw [sourceCount]; exact Nat.not_lt.mpr hasTag))
  have taggedPC : tagged.pc = wrapperPC base 0x52 := by
    rw [taggedEffect, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, header.pc, wrapper_pc_plus]
  have taggedStack : tagged.reg 2#5 = wrapperStack call.cpu := by
    rw [taggedEffect, Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide), Crypto.RISCV64.reg_advance]
    exact header.stack
  have taggedMem : tagged.mem = wrapperSavedMemory call.cpu := by rw [taggedEffect]; exact header.memory
  have taggedCount : (tagged.reg 22#5).toNat = call.sealed.bytes.size - 16 := by
    have fits : (16#64 : Addr).toNat ≤ (s.reg 22#5).toNat := by
      rw [sourceCount]
      exact hasTag
    rw [taggedEffect, Crypto.RISCV64.reg_put, if_neg (by decide), if_pos rfl,
      BitVec.toNat_sub_of_le fits, sourceCount]
    rfl
  have taggedArgs : WrapperArguments call.cpu tagged := by
    apply header.arguments.kept
    intro r inArgs
    rw [taggedEffect]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inArgs
    rcases inArgs with rfl | rfl | rfl | rfl | rfl <;>
      rw [reg_kept _ _ _ _ (by decide), Crypto.RISCV64.reg_advance]
  exact ⟨throughTag, ⟨taggedPC, taggedStack, taggedMem, ⟨taggedArgs, taggedCount⟩⟩⟩

theorem seal_header_native {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size) :
    Serial base call.cpu (sealedEvents call.cpu) (afterTagLength call.cpu) ∧ TaggedHeader call (afterTagLength call.cpu) := by
  obtain ⟨start, header⟩ := read_sealed_native call
  exact seal_header_native_at call hasTag start header

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2100000 in
theorem read_capacity_native {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size) :
    Serial base call.cpu (capacityEvents call.cpu) (afterOutputHeader call.cpu) ∧ CapacityHeader call (afterOutputHeader call.cpu) := by
  let tagged := afterTagLength call.cpu
  let checked := afterOutputHeader call.cpu
  obtain ⟨throughTag, previous⟩ := seal_header_native call hasTag
  have taggedPC := previous.pc
  have taggedArgs := previous.work.arguments
  have taggedMem := previous.mem
  have readOut : tagged.mem.canRead (tagged.reg 21#5) 8 = true := by
    rw [taggedArgs.output]
    have valid := caller_region_read _ _ call.outputAccess.valid call.outputAccess.bytes 0 8
      (by change 0 + 8 ≤ call.outputExtent; exact call.headers)
    exact throughTag.keeps_read _ _ (by simpa only [outputBuffer, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using valid)
  have data : DataGrants readCapacityArgs tagged := by
    apply output_header_grants
    have aligned : (tagged.reg 21#5).toNat % 8 = 0 := by
      rw [show tagged.reg 21#5 = _ from taggedArgs.output]
      exact call.outputAligned
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, beq_self_eq_true, Bool.true_and]
    exact readOut
  have cap := wrapper_fragment_data frame_code_bound.2.2.2.1 taggedPC (throughTag.keeps_wrapper call) call.aligned
    (throughTag.keeps_placement call.wrapperPlacement) (call.permissions.preserved throughTag.keeps_permission) call.ram data
  have throughHeader : Serial base call.cpu _ checked := throughTag.append cap
  have checkedEffect : checked = _ := output_header_effect tagged
  have checkedPC : checked.pc = wrapperPC base 0x5a := by
    rw [checkedEffect]
    change tagged.pc + 8#64 = _
    rw [taggedPC, wrapper_pc_plus]
  have checkedValue : checked.reg 5#5 = wrapperOutputCapacity call.cpu := by
    rw [checkedEffect, reg_kept _ _ _ _ (by decide), Crypto.RISCV64.reg_put, if_neg (by decide), if_pos rfl,
      taggedMem, taggedArgs.output]
    unfold wrapperOutputCapacity
    apply read64_eq_of_cells
    intro i
    exact writeWords_outside _ _ _ _ _ ((wrapper_header_read call).capacity i)
  have checkedMin : checked.reg 6#5 = 24#64 := by
    rw [checkedEffect, Crypto.RISCV64.reg_put, if_neg (by decide), if_pos rfl]
  have checkedRegs (r : Reg) (h6 : r ≠ 6#5) (h5 : r ≠ 5#5) (h10 : r ≠ 10#5) :
      checked.reg r = tagged.reg r := by
    rw [checkedEffect, reg_kept _ _ _ _ h6, reg_kept _ _ _ _ h5, reg_kept _ _ _ _ h10, Crypto.RISCV64.reg_advance]
  have checkedStack : checked.reg 2#5 = wrapperStack call.cpu := by
    rw [checkedRegs _ (by decide) (by decide) (by decide)]
    exact previous.stack
  have checkedMem : checked.mem = wrapperSavedMemory call.cpu := by rw [checkedEffect]; exact taggedMem
  have checkedCount : (checked.reg 22#5).toNat = call.sealed.bytes.size - 16 := by
    rw [checkedRegs _ (by decide) (by decide) (by decide)]
    exact previous.work.count
  have args : WrapperArguments call.cpu checked := by
    apply taggedArgs.kept
    intro r known
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl | rfl <;>
      exact checkedRegs _ (by decide) (by decide) (by decide)
  exact ⟨throughHeader, ⟨checkedPC, checkedStack, checkedMem, checkedValue, checkedMin, ⟨args, checkedCount⟩⟩⟩

set_option maxRecDepth 11500 in
set_option maxHeartbeats 2600000 in
theorem ready_for_auth {base : Addr} (call : Invocation base)
    (hasTag : 16 ≤ call.sealed.bytes.size) (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    Serial base call.cpu (guardEvents call.cpu) (afterGuards call.cpu) ∧ ReadyForAuth call (afterGuards call.cpu) := by
  let checked := afterOutputHeader call.cpu
  obtain ⟨throughHeader, header⟩ := read_capacity_native call hasTag
  have checkedPC := header.pc
  have checkedValue := header.value
  have checkedMin := header.minimum
  have checkedCount := header.work.count
  have branchOut : checkCapacity.step checked = checked.advance 4 := by
    rw [checkCapacity, branch_step, checkedValue, checkedMin]
    exact if_neg (by change ¬ (wrapperOutputCapacity call.cpu).toNat < 24; omega)
  have countPC : (checkCapacity.step checked).pc = wrapperPC base 0x5e := by
    rw [branchOut, Crypto.RISCV64.pc_advance, checkedPC, wrapper_pc_plus]
  have bc := wrapper_fragment_data frame_code_bound.2.2.2.2.1 checkedPC (throughHeader.keeps_wrapper call) call.aligned
    (throughHeader.keeps_placement call.wrapperPlacement) (call.permissions.preserved throughHeader.keeps_permission) call.ram
    (show DataGrants [checkCapacity] checked from ⟨rfl, trivial⟩)
  rw [run_single] at bc
  have throughBranch : Serial base call.cpu _ (checkCapacity.step checked) := throughHeader.append bc
  have check := wrapper_fragment_data frame_code_bound.2.2.2.2.2.1 countPC (throughBranch.keeps_wrapper call) call.aligned
    (throughBranch.keeps_placement call.wrapperPlacement) (call.permissions.preserved throughBranch.keeps_permission) call.ram
    (show DataGrants [subtractHeader, checkCount] (checkCapacity.step checked) from ⟨rfl, rfl, trivial⟩)
  have resume : afterGuards call.cpu = runDecoded [subtractHeader, checkCount] (checkCapacity.step checked) := by
    change capacityGuard checked = _
    rw [capacityGuard, if_pos (by simp only [branchOut, Crypto.RISCV64.pc_advance])]
    unfold runDecoded
    rfl
  have shape := capacity_guard_effect checked checkedMin
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [resume]
    exact throughHeader.append (bc.append check)
  · change (capacityGuard checked).pc = _
    rw [shape.1, checkedValue, checkedCount, if_neg (Nat.not_lt.mpr room), checkedPC, wrapper_pc_plus]
  · exact shape.2.2.1.trans header.stack
  · exact shape.2.1.trans header.mem
  · have regs (r : Reg) (keep : r ≠ 5#5) : (capacityGuard checked).reg r = checked.reg r := by
      rw [show capacityGuard checked = _ from resume]
      simp only [runDecoded, List.foldl_cons, List.foldl_nil, branchOut]
      change (checkCount.step (((checked.advance 4).advance 4).put 5#5 _)).reg r = _
      have afterCount (s : CPU) : (checkCount.step s).reg r = s.reg r := by
        rw [checkCount, branch_step]
        split <;> rfl
      rw [afterCount, reg_kept _ _ _ _ keep, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_advance]
    constructor
    · apply header.work.arguments.kept
      intro r inArgs
      have different : r ≠ 5#5 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inArgs
        rcases inArgs with rfl | rfl | rfl | rfl | rfl <;> decide
      exact regs r different
    · change ((capacityGuard checked).reg 22#5).toNat = _
      rw [regs _ (by decide)]
      exact checkedCount

end Crypto.AES128GCMAD.RISCV64
