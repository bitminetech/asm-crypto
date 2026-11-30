import Proofs.ChaCha20.X86Block
import Proofs.ChaCha20.X86XorStep

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 read64_write64)
open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (q_trunc)

def streamKey (s : Cpu) : Val := s.regs.get .rbx
def streamNonce (s : Cpu) : Val := s.regs.get .rbp
def streamCounter (s : Cpu) : UInt32 := UInt32.ofBitVec ((s.regs.get .r12).setWidth 32)

def callStack (s : Cpu) : Val := s.regs.get .rsp - 8#64
def callTarget (s : Cpu) : Val := s.rip - 421#64
def callReturn (s : Cpu) : Val := s.rip + 17#64
def constantAddress (s : Cpu) : Val := callTarget s + 0x480#64

def callRegisters (s : Cpu) : Regs :=
  (((s.regs.set .rdi (streamKey s)).set .rsi ((streamCounter s).toBitVec.setWidth 64)).set
    .rdx (streamNonce s)).set .rcx (s.regs.get .rsp)

def blockEntry (s : Cpu) : Cpu := {s with
  regs := (callRegisters s).set .rsp (callStack s)
  rip := callTarget s
  mem := s.mem.writeSize .q (callStack s) (callReturn s)}

def enterBlock (s : Cpu) : Cpu := execute (blockArguments ++ [localBlockCall]) s

theorem move_q (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step (move d r) s = {s with regs := s.regs.set d (s.regs.get r), rip := s.rip + 3#64} := by
  rw [move, step_mov_reg_reg _ _ _ live]
  simp [Cpu.getReg, q_trunc, Value.writeView_q]

theorem move_d (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step (move d r .d) s = {s with
      regs := s.regs.set d (((s.regs.get r).setWidth 32).setWidth 64)
      rip := s.rip + 3#64} := by
  have low (v : Val) : Value.trunc .d v = (v.setWidth 32).setWidth 64 := by
    simp only [Value.trunc, Size.mask]
    bv_kernel
  rw [move, step_mov_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.writeView, low, BitVec.setWidth_setWidth]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem call_effect (s : Cpu) (live : s.stopped = false) (target : canonical (callTarget s) = true) :
    enterBlock s = blockEntry s := by
  have ms : s.ms = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp live)
  let pre := execute blockArguments s
  have regs : pre = {s with regs := callRegisters s, rip := s.rip + 12#64} := by
    change step (move .rcx .rsp) (step (move .rdx .rbp) (step (move .rsi .r12 .d)
      (step (move .rdi .rbx) s))) = _
    simp (disch := exact ms) only [move_q, move_d]
    simp (config := { decide := true }) [callRegisters, streamKey, streamNonce, streamCounter, BitVec.add_assoc]
  have address : pre.rip + 5#64 + -438#64 = callTarget s := by
    rw [regs]
    simp [callTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  change step localBlockCall pre = _
  have preMS : pre.ms = none := by rw [regs]; exact ms
  have targetPC : canonical (pre.rip + 5#64 + -438#64) = true := by rw [address]; exact target
  rw [localBlockCall, step_call_rel _ preMS targetPC, address, regs]
  simp (config := { decide := true }) [blockEntry, callStack, callReturn, callRegisters, BitVec.add_assoc]

structure NestedEntry (s : Cpu) : Prop where
  live : s.stopped = false
  target : canonical (callTarget s) = true
  round : canonical (callTarget s + 53#64) = true
  link : canonical (callReturn s) = true
  constant : s.readMem128 (constantAddress s) = constantVector
  keyStack : ∀ i < 32, 8 ≤ (atByte (streamKey s) i - callStack s).toNat
  nonceStack : ∀ i < 12, 8 ≤ (atByte (streamNonce s) i - callStack s).toNat
  constantStack : ∀ i < 16, 8 ≤ (atByte (constantAddress s) i - callStack s).toNat

def nestedBlock (s : Cpu) : Cpu := runBlock (enterBlock s)

structure NestedResult (s out : Cpu) : Prop where
  bytes : readBytes (byteView out.mem) (s.regs.get .rsp) 64 =
    Crypto.Reference.chacha20Block (readBytes (byteView s.mem) (streamKey s) 32)
      (streamCounter s) (readBytes (byteView s.mem) (streamNonce s) 12)
  returns : out.rip = callReturn s
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.stopped = false
  keeps : ∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r ≠ .rsp →
    out.regs.get r = s.regs.get r
  exterior : ∀ a, 64 ≤ (a - s.regs.get .rsp).toNat → 8 ≤ (a - callStack s).toNat →
    (byteView out.mem).cells a = (byteView s.mem).cells a

attribute [local irreducible] runBlock enterBlock

private theorem call_memory_outside (s : Cpu) (entry : NestedEntry s) (p : Val)
    (outside : 8 ≤ (p - callStack s).toNat) :
    (byteView (enterBlock s).mem).cells p = (byteView s.mem).cells p := by
  rw [call_effect s entry.live entry.target]
  change (byteView (s.mem.writeSize .q (callStack s) (callReturn s))).cells p = _
  rw [byteView_write64]
  exact write64_cells_outside _ _ _ _ outside

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5300000 in
theorem nested_admitted (s : Cpu) (entry : NestedEntry s) :
    BlockEntry (enterBlock s) ∧
      (enterBlock s).mem.readSize .q ((enterBlock s).regs.get .rsp) = callReturn s := by
  have step := call_effect s entry.live entry.target
  let args := enterBlock s
  change args = _ at step
  have constant : args.readMem128 (args.rip + 0x480#64) = constantVector := by
    have addr : args.rip + 0x480#64 = constantAddress s := by rw [step]; rfl
    rw [addr, ← entry.constant, readMem128_reference, readMem128_reference]
    have read (off : Nat) (valid : off = 0 ∨ off = 8) :
        (byteView args.mem).read64 (atByte (constantAddress s) off) =
          (byteView s.mem).read64 (atByte (constantAddress s) off) := by
      apply read64_eq_of_cells
      intro i
      change (byteView args.mem).cells (atByte (atByte (constantAddress s) off) i.val) =
        (byteView s.mem).cells (atByte (atByte (constantAddress s) off) i.val)
      rw [atByte_add]
      apply call_memory_outside s entry
      apply entry.constantStack
      have := i.isLt
      omega
    have lo := read 0 (Or.inl rfl)
    have hi := read 8 (Or.inr rfl)
    change (byteView args.mem).read64 (constantAddress s + 0#64) =
      (byteView s.mem).read64 (constantAddress s + 0#64) at lo
    rw [BitVec.add_zero] at lo
    change (byteView args.mem).read64 (constantAddress s + 8#64) =
      (byteView s.mem).read64 (constantAddress s + 8#64) at hi
    rw [lo, hi]
  have link : args.mem.readSize .q (args.regs.get .rsp) = callReturn s := by
    rw [step]
    change (s.mem.writeSize .q (callStack s) (callReturn s)).readSize .q
      (((callRegisters s).set .rsp (callStack s)).get .rsp) = _
    rw [Regs.get_set_same, read64_write64]
  have outPtr : outputAddress args = s.regs.get .rsp := by
    rw [step]
    simp (config := { decide := true }) [blockEntry, callRegisters, outputAddress]
  refine ⟨?_, link⟩
  change BlockEntry args
  refine ⟨by rw [step]; exact entry.live, constant, by rw [step]; exact entry.round,
      by rw [link]; exact entry.link, ?_⟩
  intro i hi
  rw [outPtr, step]
  change 64 ≤ (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 i - s.regs.get .rsp).toNat
  rw [BitVec.sub_eq_add_neg _ 8#64, BitVec.add_assoc, BitVec.add_comm (s.regs.get .rsp), BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  change 64 ≤ (2 ^ 64 - 8 + i) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 5300000 in
theorem nested_effect (s : Cpu) (entry : NestedEntry s) : NestedResult s (nestedBlock s) := by
  have step := call_effect s entry.live entry.target
  let args := enterBlock s
  change args = _ at step
  let keepMem := call_memory_outside s entry
  have sameBytes (p : Val) (n : Nat) (apart : ∀ i < n, 8 ≤ (atByte p i - callStack s).toNat) :
      readBytes (byteView args.mem) p n = readBytes (byteView s.mem) p n := by
    apply Vector.ext
    intro i hi
    have preserve := keepMem _ (apart i hi)
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, atByte] at preserve ⊢
    rw [preserve]
  obtain ⟨ok, link⟩ := nested_admitted s entry
  change BlockEntry args at ok
  change args.mem.readSize .q (args.regs.get .rsp) = callReturn s at link
  have outPtr : outputAddress args = s.regs.get .rsp := by
    rw [step]
    simp (config := { decide := true }) [blockEntry, callRegisters, outputAddress]
  have keyPtr : keyAddress args = streamKey s := by
    rw [step]
    simp (config := { decide := true }) [blockEntry, callRegisters, keyAddress]
  have noncePtr : nonceAddress args = streamNonce s := by
    rw [step]
    simp (config := { decide := true }) [blockEntry, callRegisters, nonceAddress]
  have counter : UInt32.ofBitVec (blockCounter args) = streamCounter s := by
    apply UInt32.eq_of_toBitVec_eq
    rw [step]
    simp (config := { decide := true }) [blockEntry, callRegisters, blockCounter, streamCounter]
  have block := block_serial args ok
  change NestedResult s (runBlock args)
  refine ⟨?_, block.returns.trans link, ?_, block.live, ?_, ?_⟩
  · rw [← outPtr, block.reference, keyPtr, noncePtr, counter, sameBytes _ _ entry.keyStack,
      sameBytes _ _ entry.nonceStack]
  · rw [block.stack, step]
    simp [blockEntry, callStack, Regs.get_set_same, BitVec.sub_add_cancel]
  · intro r rax rdi rsi rdx rcx rsp
    rw [block.registers r rax rsp, step]
    simp [blockEntry, callRegisters, Regs.get_set_ne, Ne.symm rdi, Ne.symm rsi, Ne.symm rdx, Ne.symm rcx, Ne.symm rsp]
  · intro a scratch saved
    exact (block.exterior a (by rwa [outPtr])).trans (keepMem _ saved)

end Crypto.ChaCha20.X86_64
