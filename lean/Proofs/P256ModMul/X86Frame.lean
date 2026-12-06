import Proofs.P256ModMul.X86Invocation

namespace Crypto.P256.ModMul.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.P256.ModAdd (Words)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase savedOffset frame_saved_memory frame_saved_word)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64 savedReg)
open Crypto.Kzg.FrMul.X86_64 (outputWord)
open EthLib.Base.ByteOrder (toLE)

theorem write_bytes (m : Mem) (p : Word) (word : Words) :
    byteView (writeLimbs m p word) = writeWords (byteView m) p (outputWord word) 4 := by
  simp [writeLimbs, byteView_write64, writeWords, outputWord]

private theorem protected_stack (s : Cpu) (stackExtent : (stackRegion s).Valid)
    (resultExtent : (resultRegion s).Valid) (stackResult : (stackRegion s).Disjoint (resultRegion s))
    (word : Words) (off : Nat) (fits : off + 8 ≤ 56) :
    (writeLimbs (pushedMemory s 6) (s.regs.get .rdi) word).readSize .q
      (savedBase s + BitVec.ofNat 64 off) = (pushedMemory s 6).readSize .q
      (savedBase s + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64, write_bytes]
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  apply caller_outside_delta (resultRegion s) resultExtent
  intro insideResult
  apply stackResult _ ⟨?_, insideResult⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (stackRegion s) stackExtent _ (by
    change off + j.val < 56
    have := j.isLt
    omega)

private theorem retained_link (s : Cpu) :
    (pushedMemory s 6).readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  apply pushed_byte
  have initial : savedBase s + 48#64 = s.regs.get .rsp := BitVec.sub_add_cancel ..
  rw [← initial, BitVec.add_assoc, Crypto.ARM64.Imported.address_delta]
  change 48 ≤ (BitVec.ofNat 64 48 + BitVec.ofNat 64 j).toNat
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64)]
  omega

structure NativeResult (s out : Cpu) (answer : Words) : Prop where
  memory : byteView out.mem = writeWords (byteView (pushedMemory s 6)) (s.regs.get .rdi) (outputWord answer) 4
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : toLE 32 answer.value = referenceBytes (toLE 32 (initialModulus s))
    (toLE 32 (initialLeft s)) (toLE 32 (initialRight s))

private theorem execute_append (a b : List Instr) (s : Cpu) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

attribute [local irreducible] execute

theorem native_result_from_written (s out : Cpu) (word : Words)
    (stackExtent : (stackRegion s).Valid) (resultExtent : (resultRegion s).Valid)
    (stackResult : (stackRegion s).Disjoint (resultRegion s))
    (returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (mem : out.mem = writeLimbs (pushedMemory s 6) (s.regs.get .rdi) word)
    (sp : out.regs.get .rsp = s.regs.get .rsp - 48#64) (live : out.ms = none)
    (outValue : toLE 32 word.value = referenceBytes (toLE 32 (initialModulus s))
      (toLE 32 (initialLeft s)) (toLE 32 (initialRight s))) :
    NativeResult s (execute restore out) word ∧ (execute restore out).regs.get .rax = out.regs.get .rax := by
  have saved : out.regs.get .rsp = savedBase s := sp
  have unchanged (off : Nat) (fits : off + 8 ≤ 56) :
      out.mem.readSize .q (savedBase s + BitVec.ofNat 64 off) =
        (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 off) := by
    rw [show out.mem = _ from mem]
    exact protected_stack s stackExtent resultExtent stackResult word off fits
  have ret : out.mem.readSize .q (out.regs.get .rsp + 48#64) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [saved]
    have position : savedBase s + BitVec.ofNat 64 48 = s.regs.get .rsp := BitVec.sub_add_cancel ..
    exact (unchanged 48 (by decide)).trans ((congrArg ((pushedMemory s 6).readSize .q) position).trans
      (retained_link s))
  have checked : canonical (out.mem.readSize .q (out.regs.get .rsp + 48#64)) = true := by
    rw [ret]
    exact returnCanonical
  have finish := restore_effect out live checked
  refine ⟨⟨?_, finish.live, ?_, finish.link.trans ret, ?_, outValue⟩,
    restore_keeps_rax out live checked⟩
  · rw [finish.memory, show out.mem = _ from mem, write_bytes]
  · rw [finish.stack, saved, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · intro i
    have small : 8 * (5 - i.val) + 8 ≤ 56 := by have := i.isLt; omega
    rw [finish.registers i, saved, unchanged _ small, ← frame_saved_memory .entry s]
    change (Crypto.HMACSHA256.X86_64.enteredFrame .entry s).mem.readSize .q
      (savedBase s + BitVec.ofNat 64 (savedOffset i)) = _
    exact frame_saved_word .entry s i

theorem native_result_with_frame (s : Cpu) (inputs : InputValues s)
    (stackExtent : (stackRegion s).Valid) (resultExtent : (resultRegion s).Valid)
    (stackResult : (stackRegion s).Disjoint (resultRegion s))
    (returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    ∃ answer, NativeResult s (execute code s) answer := by
  let out := writtenState s
  obtain ⟨word, mem, sp, live, outValue⟩ := computed_output s inputs
  have run : execute code s = execute restore out := by
    rw [code_sections, execute_append, execute_append, body_state]
  rw [run]
  exact ⟨word, (native_result_from_written s out word stackExtent resultExtent stackResult
    returnCanonical mem sp live outValue).1⟩

theorem native_result {requireReducedLeft : Bool} {base : Val} (c : Invocation base requireReducedLeft) :
    ∃ answer, NativeResult c.cpu (execute code c.cpu) answer :=
  native_result_with_frame c.cpu c.inputs c.stackExtent c.resultExtent c.stackResult c.returnCanonical

end Crypto.P256.ModMul.X86_64
