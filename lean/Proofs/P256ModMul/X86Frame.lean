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

private theorem protected_stack {base : Val} (c : Invocation base) (word : Words) (off : Nat) (fits : off + 8 ≤ 56) :
    (writeLimbs (pushedMemory c.cpu 6) (c.cpu.regs.get .rdi) word).readSize .q
      (savedBase c.cpu + BitVec.ofNat 64 off) = (pushedMemory c.cpu 6).readSize .q
      (savedBase c.cpu + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64, write_bytes]
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  apply caller_outside_delta (resultRegion c.cpu) c.resultExtent
  intro insideResult
  apply c.stackResult _ ⟨?_, insideResult⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (stackRegion c.cpu) c.stackExtent _ (by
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

theorem native_result {base : Val} (c : Invocation base) :
    ∃ answer, NativeResult c.cpu (execute code c.cpu) answer := by
  let out := writtenState c.cpu
  obtain ⟨word, mem, sp, live, outValue⟩ := computed_output c.cpu c.inputs
  have saved : out.regs.get .rsp = savedBase c.cpu := sp
  have unchanged (off : Nat) (fits : off + 8 ≤ 56) :
      out.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 off) =
        (pushedMemory c.cpu 6).readSize .q (savedBase c.cpu + BitVec.ofNat 64 off) := by
    rw [show out.mem = _ from mem]
    exact protected_stack c word off fits
  have ret : out.mem.readSize .q (out.regs.get .rsp + 48#64) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
    rw [saved]
    have position : savedBase c.cpu + BitVec.ofNat 64 48 = c.cpu.regs.get .rsp := BitVec.sub_add_cancel ..
    exact (unchanged 48 (by decide)).trans ((congrArg ((pushedMemory c.cpu 6).readSize .q) position).trans
      (retained_link c.cpu))
  have checked : canonical (out.mem.readSize .q (out.regs.get .rsp + 48#64)) = true := by
    rw [ret]
    exact c.returnCanonical
  have finish := restore_effect out live checked
  have run : execute code c.cpu = execute restore out := by
    rw [code_sections, execute_append, execute_append, body_state]
  rw [run]
  refine ⟨word, ⟨?_, finish.live, ?_, finish.link.trans ret, ?_, outValue⟩⟩
  · rw [finish.memory, show out.mem = _ from mem, write_bytes]
  · rw [finish.stack, saved, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · intro i
    have small : 8 * (5 - i.val) + 8 ≤ 56 := by have := i.isLt; omega
    rw [finish.registers i, saved, unchanged _ small, ← frame_saved_memory .entry c.cpu]
    change (Crypto.HMACSHA256.X86_64.enteredFrame .entry c.cpu).mem.readSize .q
      (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) = _
    exact frame_saved_word .entry c.cpu i

end Crypto.P256.ModMul.X86_64
