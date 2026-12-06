import Proofs.AES128GCMAE.RISCVWritebackGrants
import Proofs.AES128GCMAE.RISCVStages

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.Reference (gcmRequired)

def tagPrepared (s : CPU) := runDecoded tagOperands s
def tagFirst (s : CPU) := runDecoded (storeLeWord 5 0) (tagPrepared s)
def tagBoth (s : CPU) := runDecoded (storeLeWord 6 8) (tagFirst s)
def outputReady (s : CPU) := runDecoded writeHeader (tagBoth s)

def writeTag {base : Addr} (call : Invocation base) (s : CPU) : Arm64.Memory :=
  (s.mem.write64 (tagRegion call).base (tagLow s)).write64 ((tagRegion call).base + 8#64) (tagHigh s)

def writeOutput {base : Addr} (call : Invocation base) (s : CPU) : Arm64.Memory :=
  ((writeTag call s).write64 (call.cpu.reg 14#5 + 8#64) 24).write64
    (call.cpu.reg 14#5 + 16#64) (BitVec.ofNat 64 (call.plaintext.bytes.size + 16))

def writebackEvents (s : CPU) : List (List Access) :=
  (((observations tagOperands s ++ observations (storeLeWord 5 0) (tagPrepared s)) ++
    observations (storeLeWord 6 8) (tagFirst s)) ++ observations writeHeader (tagBoth s))

structure WritebackResult {base : Addr} (call : Invocation base) (s out : CPU) : Prop where
  pc : out.pc = wrapperPC base 0x244
  stack : out.reg 2#5 = wrapperStack call.cpu
  status : out.reg 10#5 = 0#64
  memory : out.mem = writeOutput call s

attribute [local irreducible] runDecoded

private theorem tag_work {base : Addr} {call : Invocation base} {s : CPU} (work : WorkRegisters call.cpu s) :
    WorkRegisters call.cpu (tagBoth s) := by
  have keep (r : Reg) (nz : r ≠ 31#5) (a : r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 28#5) :
      (tagBoth s).reg r = s.reg r :=
    (store_le_keep (tagFirst s) 6 8 r nz).trans
      ((store_le_keep (tagPrepared s) 5 0 r nz).trans (tag_operands_keeps s r a))
  exact ⟨(keep _ (by decide) (by decide)).trans work.iv, (keep _ (by decide) (by decide)).trans work.input,
    (keep _ (by decide) (by decide)).trans work.associated, (keep _ (by decide) (by decide)).trans work.output,
    (keep _ (by decide) (by decide)).trans work.count⟩

set_option maxRecDepth 11000 in
theorem writeback_native {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (atTag : s.pc = wrapperPC base 0x1a0)
    (sp : s.reg 2#5 = wrapperStack call.cpu) (work : WorkRegisters call.cpu s)
    (payload : s.reg 23#5 = (ciphertextPayload call).base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    Serial base s (writebackEvents s) (outputReady s) ∧ WritebackResult call s (outputReady s) := by
  let prep := tagPrepared s
  let lo := tagFirst s
  let hi := tagBoth s
  have values := tag_operands_effect s
  have p0 : prep.pc = wrapperPC base 0x1bc := values.pc.trans (by rw [atTag]; exact wrapper_pc_plus base 0x1a0 28)
  have ptr : prep.reg 7#5 = (tagRegion call).base := values.target.trans (tag_address call work payload)
  have prepare := wrapper_segment call path rv_write_code.1 atTag (tag_operand_grants call path sp)
  have prepPath := path.add_wrapper prepare
  have low := store_le_value prep 5 0 (by decide)
  have p1 : lo.pc = wrapperPC base 0x1f8 := low.pc.trans (by rw [p0]; exact wrapper_pc_plus base 0x1bc 60)
  have lowRun := wrapper_segment call prepPath rv_write_code.2.1 p0 (tag_store_grants call prepPath ptr room 5 0 (by decide))
  have lowPath := prepPath.add_wrapper lowRun
  have ptr1 : lo.reg 7#5 = (tagRegion call).base := (store_le_keep prep 5 0 7 (by decide)).trans ptr
  have high := store_le_value lo 6 8 (by decide)
  have p2 : hi.pc = wrapperPC base 0x234 := high.pc.trans (by rw [p1]; exact wrapper_pc_plus base 0x1f8 60)
  have highRun := wrapper_segment call lowPath rv_write_code.2.2.1 p1 (tag_store_grants call lowPath ptr1 room 6 8 (by decide))
  have highPath := lowPath.add_wrapper highRun
  have args := tag_work work
  have header := write_header_effect hi
  have lastRun := wrapper_segment call highPath rv_write_code.2.2.2 p2 (output_header_grants call highPath args room)
  have stack : hi.reg 2#5 = wrapperStack call.cpu :=
    (store_le_keep lo 6 8 2 (by decide)).trans ((store_le_keep prep 5 0 2 (by decide)).trans
      ((tag_operands_keeps s 2 (by decide)).trans sp))
  have tag : hi.mem = writeTag call s := by
    have lowMem : lo.mem = prep.mem.write64 (prep.reg 7#5 + 0#64) (prep.reg 5#5) := low.memory
    have highMem : hi.mem = lo.mem.write64 (lo.reg 7#5 + 8#64) (lo.reg 6#5) := high.memory
    have prepMem : prep.mem = s.mem := values.memory
    have loWord : prep.reg 5#5 = tagLow s := values.tagLow
    have hiWord : lo.reg 6#5 = tagHigh s := (store_le_keep prep 5 0 6 (by decide)).trans values.tagHigh
    rw [highMem, lowMem, prepMem, ptr, ptr1, loWord, hiWord, BitVec.add_zero]
    rfl
  refine ⟨((prepare.append lowRun).append highRun).append lastRun,
    header.pc.trans (by rw [p2]; exact wrapper_pc_plus base 0x234 16), header.stack.trans stack, header.status, ?_⟩
  rw [show (outputReady s).mem = _ from header.memory, tag, args.output, output_count call args, ← BitVec.ofNat_add]
  rfl

end Crypto.AES128GCMAE.RISCV64
