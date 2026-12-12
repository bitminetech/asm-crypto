import Proofs.KzgBitReversal.X86ExchangeLoop

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def CodeCanonical (base : Val) : Prop :=
  ∀ off : Nat, off < 152 → canonical (base + BitVec.ofNat 64 off) = true

def visitCode {bits : Nat} (stride : Nat) (i : Index bits) : List Instr :=
  setupReverse ++ reverseCode bits ++ paired ++
    if i.val < (reversed bits i).val then addresses ++ exchangeCode (stride / 8) else []

structure VisitReady {bits : Nat} (stride : Nat) (i : Index bits) (s : Cpu) : Prop where
  count : s.regs.get .r13 = BitVec.ofNat 64 bits
  counter : s.regs.get .r14 = BitVec.ofNat 64 i.val
  size : s.regs.get .r12 = BitVec.ofNat 64 stride

structure IndexFrame (s out : Cpu) : Prop where
  pointer : out.regs.get .rbx = s.regs.get .rbx
  length : out.regs.get .rbp = s.regs.get .rbp
  size : out.regs.get .r12 = s.regs.get .r12
  count : out.regs.get .r13 = s.regs.get .r13
  counter : out.regs.get .r14 = s.regs.get .r14
  stack : out.regs.get .rsp = s.regs.get .rsp

theorem IndexFrame.trans {a b c : Cpu} (one : IndexFrame a b) (two : IndexFrame b c) :
    IndexFrame a c :=
  ⟨two.pointer.trans one.pointer, two.length.trans one.length, two.size.trans one.size,
    two.count.trans one.count, two.counter.trans one.counter, two.stack.trans one.stack⟩

theorem IndexFrame.from_regs {s out : Cpu} (fact : out.regs = s.regs) : IndexFrame s out := by
  constructor <;> rw [fact]

structure VisitResult {bits : Nat} (stride : Nat) (i : Index bits) (s out : Cpu) : Prop where
  values : entries (stride := stride) (s.regs.get .rbx) out.mem.read =
    visit i (entries (stride := stride) (s.regs.get .rbx) s.mem.read)
  pc : out.rip = s.rip + 86#64
  live : out.ms = none
  frame : IndexFrame s out
  outside : ∀ p, ¬(arena (s.regs.get .rbx) bits stride).Contains p → out.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem visit_effect {base : Val} {bits stride : Nat} (s : Cpu) (i : Index bits) (live : s.ms = none)
    (site : s.rip = base + 41#64) (legal : CodeCanonical base)
    (bitsFit : bits < 64) (positive : 0 < stride) (sizeFit : stride < 2 ^ 64)
    (extent : 2 ^ bits * stride ≤ 2 ^ 64) (valid : (arena (s.regs.get .rbx) bits stride).Valid)
    (multiple : stride % 16 = 0) (ready : VisitReady stride i s) :
    VisitResult stride i s (execute (visitCode stride i) s) := by
  let initialized := execute setupReverse s
  let flipped := execute (reverseCode bits) initialized
  let compared := execute paired flipped
  obtain ⟨setupRegs, setupPC, setupMem, setupLive⟩ := reverse_setup s live
  have initFrame : IndexFrame s initialized := by
    constructor <;> rw [setupRegs] <;> simp (config := {decide := true}) [Regs.get_set_ne]
  have initCount : initialized.regs.get .rcx = BitVec.ofNat 64 bits := by
    rw [setupRegs, Regs.get_set_same, ready.count]
  have start : initialized.rip = base + 50#64 := by rw [setupPC, site, BitVec.add_assoc]; rfl
  have finish : canonical (initialized.rip + 23#64) = true := by
    rw [start, BitVec.add_assoc]
    exact legal 73 (by decide)
  have reverse := reverse_loop bits initialized setupLive (by omega) initCount (by rw [start]; exact legal 50 (by decide)) finish
  have baseFrame : IndexFrame initialized flipped := by
    constructor <;> exact reverse.keeps.regs _ (by decide) (by decide) (by decide) (by decide)
  have reverseFrame := initFrame.trans baseFrame
  have revReg : flipped.regs.get .r15 = BitVec.ofNat 64 (reversed bits i).val := by
    rw [reverse.accumulator, setupRegs]
    have inputFit : i.val < 2 ^ 64 := i.isLt.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) bitsFit)
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, ready.counter]
    change reverseWordLoop bits (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 0) = _
    rw [reverse_word_loop bits i.val 0 inputFit, reverseLoop_reference]
  have pairPC : flipped.rip = base + 73#64 := by rw [reverse.pc, start, BitVec.add_assoc]; rfl
  have pairDest : canonical (flipped.rip + 54#64) = true := by
    rw [pairPC, BitVec.add_assoc]
    exact legal 127 (by decide)
  obtain ⟨pc, regs, memory, comparedLive⟩ := paired_effect flipped reverse.keeps.live pairDest
  have frame : IndexFrame s compared := reverseFrame.trans (IndexFrame.from_regs regs)
  have pointer : compared.regs.get .rbx = s.regs.get .rbx := frame.pointer
  have index : compared.regs.get .r14 = s.regs.get .r14 := frame.counter
  have size : compared.regs.get .r12 = s.regs.get .r12 := frame.size
  have finalIndex : compared.regs.get .r15 = BitVec.ofNat 64 (reversed bits i).val := by rw [regs, revReg]
  have sameMem : compared.mem = s.mem := memory.trans (reverse.keeps.memory.trans setupMem)
  have comparison : (flipped.regs.get .r14).toNat < (flipped.regs.get .r15).toNat ↔ i.val < (reversed bits i).val := by
    have bound : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) bitsFit
    rw [reverseFrame.counter, ready.counter, revReg, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (i.isLt.trans bound), Nat.mod_eq_of_lt ((reversed bits i).isLt.trans bound)]
  have comparedPC : compared.rip = s.rip + (if i.val < (reversed bits i).val then 37#64 else 86#64) := by
    rw [pc, reverse.pc, setupPC]
    by_cases swaps : i.val < (reversed bits i).val <;> simp [comparison, swaps, BitVec.add_assoc]
  by_cases swaps : i.val < (reversed bits i).val
  · let positioned := execute addresses compared
    let out := execute (exchangeCode (stride / 8)) positioned
    obtain ⟨posRegs, posPC, posMem, posLive⟩ := addresses_effect compared comparedLive
    have a : positioned.regs.get .rsi = s.regs.get .rbx + BitVec.ofNat 64 (i.val * stride) := by
      rw [posRegs]
      simp (config := {decide := true}) [Regs.get_set_ne, pointer, index, size,
        ready.counter, ready.size, BitVec.ofNat_mul]
    have b : positioned.regs.get .rdi = s.regs.get .rbx + BitVec.ofNat 64 ((reversed bits i).val * stride) := by
      rw [posRegs]
      simp (config := {decide := true}) [Regs.get_set_ne, pointer, size,
        ready.size, finalIndex, BitVec.ofNat_mul]
    have start : positioned.rip = s.rip + 60#64 := by rw [posPC, comparedPC, if_pos swaps, BitVec.add_assoc]; rfl
    have loopLegal : canonical positioned.rip = true := by
      rw [start, site, BitVec.add_assoc]
      exact legal 101 (by decide)
    have count : positioned.regs.get .rcx = BitVec.ofNat 64 (8 * (stride / 8)) := by
      rw [posRegs, Regs.get_set_same, frame.size, ready.size, show 8 * (stride / 8) = stride by omega]
    have tail := exchange_loop (stride / 8) positioned posLive loopLegal (by omega) count
    have bytes : out.mem = exchangeMemory (stride / 8) s.mem
        (s.regs.get .rbx + BitVec.ofNat 64 (i.val * stride))
        (s.regs.get .rbx + BitVec.ofNat 64 ((reversed bits i).val * stride)) := by
      rw [tail.memory, posMem, sameMem, a, b]
    have posFrame : IndexFrame compared positioned := by
      constructor <;> rw [posRegs] <;> simp (config := {decide := true}) [Regs.get_set_ne]
    have exchangeFrame : IndexFrame positioned out := by
      constructor <;> exact tail.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have code : execute (visitCode stride i) s = out := by
      rw [visitCode, if_pos swaps, execute_append, execute_append, execute_append, execute_append]
    rw [code]
    refine ⟨?_, ?_, tail.live, (frame.trans posFrame).trans exchangeFrame, ?_⟩
    · funext row byte
      have different : i ≠ reversed bits i := fun h => (Nat.ne_of_lt swaps) (congrArg Fin.val h)
      have inside : 0 ≤ byte.val ∧ byte.val < 0 + 8 * (stride / 8) := by have := byte.isLt; omega
      have readSwap := exchange_memory_byte (s.regs.get .rbx) s.mem extent i (reversed bits i)
        different (stride / 8) 0 (by omega) row byte
      simp only [Nat.add_zero, if_pos inside] at readSwap
      change out.mem.read (address (s.regs.get .rbx) row byte) = _
      rw [bytes]
      simpa only [entries, visit, if_pos swaps, swap, ite_apply, Nat.add_zero, if_pos inside] using readSwap
    · rw [tail.pc, start, if_neg (by omega : stride / 8 ≠ 0), BitVec.add_assoc]
      rfl
    · intro p outside
      rw [bytes]
      exact exchange_memory_outside (s.regs.get .rbx) s.mem valid i (reversed bits i) (stride / 8) 0
        (by omega) p outside
  · have code : execute (visitCode stride i) s = compared := by
      rw [visitCode, if_neg swaps, List.append_nil, execute_append, execute_append]
    rw [code]
    exact ⟨by simp [sameMem, visit, swaps], by rwa [if_neg swaps] at comparedPC, comparedLive, frame, fun p _ => congrArg (·.read p) sameMem⟩

end Crypto.KzgBitReversal.X86_64
