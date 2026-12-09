import Proofs.BlsFpMul.X86ADXNumeric
import Proofs.BlsFpMul.X86StandardFrame
import Proofs.BlsFpMul.X86Frame
import Proofs.X86_64.Memory64
import Proofs.BlsFpNeg.ARM64Serial

namespace Crypto.BlsFpMul.X86_64.ADX

open Crypto.BlsFpMul.X86_64
open Crypto.BlsFpMul.X86_64.StandardCall (entry leave leave_effect)

open X86
open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.Kzg.FrMul (pack)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveRegister)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside address_reconstruct)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64 read64_write64)

def savedBase (s : Cpu) : Word := s.regs.get .rsp - 56#64
def stackRegion (s : Cpu) : Region := ⟨savedBase s, 64⟩
def resultRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, 48⟩


def savedMemory (m : Mem) (base : Word) (value : GPR → Word) : Mem :=
  let at48 := m.writeSize .q (base + 48#64) (value .rbx)
  let at40 := at48.writeSize .q (base + 40#64) (value .rbp)
  let at32 := at40.writeSize .q (base + 32#64) (value .r12)
  let at24 := at32.writeSize .q (base + 24#64) (value .r13)
  let at16 := at24.writeSize .q (base + 16#64) (value .r14)
  let at8 := at16.writeSize .q (base + 8#64) (value .r15)
  at8.writeSize .q base (value .rdx)

theorem base_offset (p off : Word) : p - 56#64 + off = p + (off - 56#64) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  ac_rfl

set_option maxRecDepth 12000 in
theorem saved_memory (s : Cpu) : (afterSave s).mem = savedMemory s.mem (savedBase s) s.regs.get := by
  exact Crypto.BlsFpMul.X86_64.StandardCall.saved_memory s


private theorem read64_outside_write (m : Mem) (write read value : Word)
    (outside : ∀ j : Fin 8, 8 ≤ ((read + BitVec.ofNat 64 j.val) - write).toNat) :
    (m.writeSize .q write value).readSize .q read = m.readSize .q read := by
  rw [byteView_read64, byteView_write64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  exact write64_cells_outside _ _ _ _ (outside j)

private theorem distinct_slots (base : Word) (stored read : Nat) (h : stored < 8) (r : read < 8)
    (other : read ≠ stored) (j : Fin 8) :
    8 ≤ (base + BitVec.ofNat 64 (8 * read) + BitVec.ofNat 64 j.val -
      (base + BitVec.ofNat 64 (8 * stored))).toNat := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub]
  have jBound := j.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * read + j.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * stored < 2 ^ 64)]
  omega

private theorem read_other_slot (m : Mem) (base value : Word) (stored read : Nat)
    (h : stored < 8) (r : read < 8) (other : read ≠ stored) :
    (m.writeSize .q (base + BitVec.ofNat 64 (8 * stored)) value).readSize .q (base + BitVec.ofNat 64 (8 * read)) =
      m.readSize .q (base + BitVec.ofNat 64 (8 * read)) :=
  read64_outside_write _ _ _ _ (distinct_slots base stored read h r other)


private theorem memory_slots (m : Mem) (base : Word) (values : GPR → Word) :
    let saved := savedMemory m base values
    saved.readSize .q base = values .rdx ∧ saved.readSize .q (base + 8#64) = values .r15 ∧
      saved.readSize .q (base + 16#64) = values .r14 ∧ saved.readSize .q (base + 24#64) = values .r13 ∧
      saved.readSize .q (base + 32#64) = values .r12 ∧ saved.readSize .q (base + 40#64) = values .rbp ∧
      saved.readSize .q (base + 48#64) = values .rbx ∧
      saved.readSize .q (base + 56#64) = m.readSize .q (base + 56#64) := by
  have away (m : Mem) (v : Word) (i j : Nat) (hi : i < 8) (hj : j < 8) (apart : j ≠ i) :=
    read_other_slot m base v i j hi hj apart
  have away0 (m : Mem) (v : Word) (j : Nat) (hj : j < 8) (apart : j ≠ 0) :
      (m.writeSize .q base v).readSize .q (base + BitVec.ofNat 64 (8 * j)) =
        m.readSize .q (base + BitVec.ofNat 64 (8 * j)) := by
    simpa using away m v 0 j (by decide) hj apart
  dsimp only [savedMemory]
  refine ⟨read64_write64 .., ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [away0 _ _ 1 (by decide) (by decide), read64_write64]
  · rw [away0 _ _ 2 (by decide) (by decide), away _ _ 1 2 (by decide) (by decide) (by decide),
      read64_write64]
  · rw [away0 _ _ 3 (by decide) (by decide), away _ _ 1 3 (by decide) (by decide) (by decide),
      away _ _ 2 3 (by decide) (by decide) (by decide), read64_write64]
  · rw [away0 _ _ 4 (by decide) (by decide), away _ _ 1 4 (by decide) (by decide) (by decide),
      away _ _ 2 4 (by decide) (by decide) (by decide), away _ _ 3 4 (by decide) (by decide) (by decide),
      read64_write64]
  · rw [away0 _ _ 5 (by decide) (by decide), away _ _ 1 5 (by decide) (by decide) (by decide),
      away _ _ 2 5 (by decide) (by decide) (by decide), away _ _ 3 5 (by decide) (by decide) (by decide),
      away _ _ 4 5 (by decide) (by decide) (by decide), read64_write64]
  · rw [away0 _ _ 6 (by decide) (by decide), away _ _ 1 6 (by decide) (by decide) (by decide),
      away _ _ 2 6 (by decide) (by decide) (by decide), away _ _ 3 6 (by decide) (by decide) (by decide),
      away _ _ 4 6 (by decide) (by decide) (by decide), away _ _ 5 6 (by decide) (by decide) (by decide),
      read64_write64]
  · rw [away0 _ _ 7 (by decide) (by decide), away _ _ 1 7 (by decide) (by decide) (by decide),
      away _ _ 2 7 (by decide) (by decide) (by decide), away _ _ 3 7 (by decide) (by decide) (by decide),
      away _ _ 4 7 (by decide) (by decide) (by decide), away _ _ 5 7 (by decide) (by decide) (by decide),
      away _ _ 6 7 (by decide) (by decide) (by decide)]

structure SavedFrame (s : Cpu) : Prop where
  destination : (afterSave s).mem.readSize .q (savedBase s) = s.regs.get .rdx
  r15 : (afterSave s).mem.readSize .q (savedBase s + 8#64) = s.regs.get .r15
  r14 : (afterSave s).mem.readSize .q (savedBase s + 16#64) = s.regs.get .r14
  r13 : (afterSave s).mem.readSize .q (savedBase s + 24#64) = s.regs.get .r13
  r12 : (afterSave s).mem.readSize .q (savedBase s + 32#64) = s.regs.get .r12
  rbp : (afterSave s).mem.readSize .q (savedBase s + 40#64) = s.regs.get .rbp
  rbx : (afterSave s).mem.readSize .q (savedBase s + 48#64) = s.regs.get .rbx
  link : (afterSave s).mem.readSize .q (savedBase s + 56#64) = s.mem.readSize .q (s.regs.get .rsp)

theorem saved_frame (s : Cpu) : SavedFrame s := by
  obtain ⟨dst, r15, r14, r13, r12, rbp, rbx, ret⟩ := memory_slots s.mem (savedBase s) s.regs.get
  have top : savedBase s + 56#64 = s.regs.get .rsp := BitVec.sub_add_cancel ..
  constructor <;> rw [saved_memory]
  · exact dst
  · exact r15
  · exact r14
  · exact r13
  · exact r12
  · exact rbp
  · exact rbx
  · exact ret.trans (congrArg (s.mem.readSize .q) top)

theorem writes_bytes (m : Mem) (base : Word) (words : Words) :
    byteView (Crypto.BlsFpMul.X86_64.writeWords m base words) =
      Crypto.HMACSHA256.ARM64.writeWords (byteView m) base (nthWord words) 6 := by
  simp [Crypto.BlsFpMul.X86_64.writeWords, byteView_write64, Crypto.HMACSHA256.ARM64.writeWords, nthWord]

def reducedState (s : Cpu) : Cpu := execute reductionCode (execute (roundSequence 48 roundPlan) (execute entry s))
def writtenState (s : Cpu) : Cpu := execute stores (reducedState s)

structure OutputFrame (s out : Cpu) (answer : Words) : Prop where
  memory : byteView out.mem = Crypto.HMACSHA256.ARM64.writeWords (byteView (afterSave s).mem) (s.regs.get .rdx) (nthWord answer) 6
  live : out.ms = none
  stack : out.regs.get .rsp = savedBase s
  value : answer.value = referenceValue (pack (wordsAt (afterSave s).mem (s.regs.get .rdi)))
    (pack (wordsAt (afterSave s).mem (s.regs.get .rsi)))

set_option maxRecDepth 12000 in
theorem written_output (s : Cpu) (base : Word) (can : Inputs s base) :
    OutputFrame s (writtenState s) (accumWords (reducedState s)) := by
  let reduced := reducedState s
  obtain ⟨value, memory, alive, sp⟩ := numeric_result s base can
  have reducedMem : reduced.mem = (afterSave s).mem := memory
  have reducedStack : reduced.regs.get .rsp = savedBase s := sp
  have ptr : outputAddress reduced = s.regs.get .rdx := by
    rw [outputAddress, reducedMem, reducedStack]
    exact (saved_frame s).destination
  obtain ⟨written, saved, _, live⟩ := write_effect reduced alive
  refine ⟨?_, live, saved.trans sp, value⟩
  have memory : (writtenState s).mem = Crypto.BlsFpMul.X86_64.writeWords reduced.mem (outputAddress reduced) (accumWords reduced) := written
  rw [memory, writes_bytes, ptr, reducedMem]

private theorem restore_read (s out : Cpu) (answer : Words) (wrote : OutputFrame s out answer)
    (stack : (stackRegion s).Valid) (result : (resultRegion s).Valid) (apart : (stackRegion s).Disjoint (resultRegion s))
    (off : Nat) (fits : off + 8 ≤ 64) :
    out.mem.readSize .q (savedBase s + BitVec.ofNat 64 off) =
      (afterSave s).mem.readSize .q (savedBase s + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64, wrote.memory]
  apply read64_eq_of_cells
  intro i
  apply writeWords_outside
  apply caller_outside_delta (resultRegion s) result
  intro resultByte
  apply apart _ ⟨?_, resultByte⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (stackRegion s) stack _ (by
    change off + i.val < 64
    have := i.isLt
    omega)

structure NativeResult (s out : Cpu) (answer : Words) : Prop where
  memory : byteView out.mem = Crypto.HMACSHA256.ARM64.writeWords (byteView (afterSave s).mem) (s.regs.get .rdx) (nthWord answer) 6
  live : out.ms = none
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  rbx : out.regs.get .rbx = s.regs.get .rbx
  rbp : out.regs.get .rbp = s.regs.get .rbp
  r12 : out.regs.get .r12 = s.regs.get .r12
  r13 : out.regs.get .r13 = s.regs.get .r13
  r14 : out.regs.get .r14 = s.regs.get .r14
  r15 : out.regs.get .r15 = s.regs.get .r15
  value : answer.value = referenceValue (pack (wordsAt (afterSave s).mem (s.regs.get .rdi)))
    (pack (wordsAt (afterSave s).mem (s.regs.get .rsi)))

theorem serial_partition :
    stagedCode = (((entry ++ roundSequence 48 roundPlan) ++ reductionCode) ++ stores) ++ StandardCall.leave := by
  simp only [stagedCode, roundSequence, roundPlan, nextRound, reductionCode, List.append_assoc]
  norm_num

theorem serial_execution (s : Cpu) : execute stagedCode s = execute StandardCall.leave (writtenState s) := by
  simp only [serial_partition, execute, List.foldl_append, writtenState, reducedState]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem native_result (s : Cpu) (base : Word) (can : Inputs s base)
    (stack : (stackRegion s).Valid) (result : (resultRegion s).Valid) (apart : (stackRegion s).Disjoint (resultRegion s))
    (canonicalReturn : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    NativeResult s (execute stagedCode s) (accumWords (reducedState s)) := by
  let before := writtenState s
  have status := written_output s base can
  have saved := saved_frame s
  have slot (i : Nat) (fits : i + 8 ≤ 64) :
      before.mem.readSize .q (savedBase s + BitVec.ofNat 64 i) =
        (afterSave s).mem.readSize .q (savedBase s + BitVec.ofNat 64 i) :=
    restore_read s before _ status stack result apart i fits
  have link : before.mem.readSize .q (before.regs.get .rsp + 56#64) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [status.stack]
    exact (slot 56 (by decide)).trans saved.link
  have canonical : canonical (before.mem.readSize .q (before.regs.get .rsp + 56#64)) = true := by
    rw [link]
    exact canonicalReturn
  obtain ⟨sp, pc, zero, r13, r12, rbp, rbx, r14, r15, mem, live⟩ := leave_effect before status.live canonical
  rw [serial_execution]
  refine ⟨(congrArg byteView mem).trans status.memory, live, pc.trans link, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, status.value⟩
  · rw [sp, status.stack, savedBase, base_offset] <;> rfl
  · exact zero
  · rw [rbx, status.stack]
    exact (slot 48 (by decide)).trans saved.rbx
  · rw [rbp, status.stack]
    exact (slot 40 (by decide)).trans saved.rbp
  · rw [r12, status.stack]
    exact (slot 32 (by decide)).trans saved.r12
  · rw [r13, status.stack]
    exact (slot 24 (by decide)).trans saved.r13

  · rw [r14, status.stack]
    exact (slot 16 (by decide)).trans saved.r14
  · rw [r15, status.stack]
    exact (slot 8 (by decide)).trans saved.r15

end Crypto.BlsFpMul.X86_64.ADX
