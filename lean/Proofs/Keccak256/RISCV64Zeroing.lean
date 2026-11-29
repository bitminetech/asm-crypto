import Proofs.Keccak256.RISCV64Permutation

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)

inductive ZeroBuffer where
  | state
  | tail

def ZeroBuffer.words : ZeroBuffer → Nat
  | .state => 25
  | .tail => 17

def ZeroBuffer.address (buffer : ZeroBuffer) (cpu : CPU) : Addr :=
  match buffer with
  | .state => cpu.reg 2#5
  | .tail => cpu.reg 29#5

def ZeroBuffer.loopOffset : ZeroBuffer → Nat
  | .state => 0x16
  | .tail => 0x3a

def ZeroBuffer.exitOffset : ZeroBuffer → Nat
  | .state => 0x28
  | .tail => 0x48

def ZeroBuffer.code : ZeroBuffer → List Op
  | .state =>
    [.core (.scalar ⟨.add 6#5 2#5 5#5, 4⟩),
     .core (.scalar ⟨.store .double 0#5 6#5 0#64, 4⟩),
     .core (.scalar ⟨.addi 5#5 5#5 8#64, 2⟩),
     .core (.scalar ⟨.addi 6#5 0#5 200#64, 4⟩),
     .core (.scalar ⟨.branch .ltu 5#5 6#5 0xfffffffffffffff2#64, 4⟩)]
  | .tail =>
    [.core (.scalar ⟨.add 30#5 29#5 5#5, 4⟩),
     .core (.scalar ⟨.store .double 0#5 30#5 0#64, 4⟩),
     .core (.scalar ⟨.addi 5#5 5#5 8#64, 2⟩),
     .core (.scalar ⟨.branch .ltu 5#5 28#5 0xfffffffffffffff6#64, 4⟩)]

theorem zeroState_decoded :
    [0x16, 0x1a, 0x1e, 0x20, 0x24].map decodeAt =
      ZeroBuffer.state.code.map some := by decide +kernel

theorem zeroTail_decoded :
    [0x3a, 0x3e, 0x42, 0x44].map decodeAt =
      ZeroBuffer.tail.code.map some := by decide +kernel

def ZeroBuffer.atLoop (buffer : ZeroBuffer) (base : Addr) (index : Nat) : Addr :=
  base + BitVec.ofNat 64 (if index < buffer.words then buffer.loopOffset else buffer.exitOffset)

def ZeroBuffer.rate : ZeroBuffer → CPU → Prop
  | .state, _ => True
  | .tail, cpu => cpu.reg 28#5 = 136#64

structure ZeroReady (buffer : ZeroBuffer) (base : Addr) (cpu : CPU) (index : Nat) : Prop where
  pc : cpu.pc = buffer.atLoop base index
  indexAt : cpu.reg 5#5 = BitVec.ofNat 64 (8 * index)
  rate : buffer.rate cpu

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem zero_cycle (buffer : ZeroBuffer) (base : Addr) (cpu : CPU) (index : Nat)
    (inside : index < buffer.words) (entry : ZeroReady buffer base cpu index) :
    let next := runRoundCode buffer.code cpu
    ZeroReady buffer base next (index + 1) ∧ buffer.address next = buffer.address cpu ∧
      next.mem = cpu.mem.write64 (wordAddress (buffer.address cpu) index) 0#64 := by
  have bound : index < 25 := by cases buffer <;> simp [ZeroBuffer.words] at inside <;> omega
  have inc : BitVec.ofNat 64 (8 * index) + 8#64 = BitVec.ofNat 64 (8 * (index + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have moreWords (limit : Nat) (cap : limit ≤ 25) :
      (BitVec.ofNat 64 (8 * (index + 1))).ult (BitVec.ofNat 64 (8 * limit)) = decide (index + 1 < limit) := by
    rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * (index + 1) < 2^64),
      Nat.mod_eq_of_lt (by omega : 8 * limit < 2^64)]
    by_cases more : index + 1 < limit <;> simp [more, show 8 * (index + 1) < 8 * limit ↔ index + 1 < limit by omega]
  have indexAt := entry.indexAt
  have rate := entry.rate
  have atPc := entry.pc
  cases buffer <;> refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals simp only [ZeroBuffer.words] at inside
  all_goals
    simp only [ZeroBuffer.atLoop, ZeroBuffer.rate, ZeroBuffer.words, ZeroBuffer.loopOffset,
      ZeroBuffer.exitOffset, if_pos inside] at atPc rate ⊢
  all_goals
    simp (config := { decide := true }) [runRoundCode, ZeroBuffer.code, ZeroBuffer.address,
      Op.step, HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken,
      Crypto.RISCV64.Width.store, indexAt, inc, rate, atPc, wordAddress,
      BitVec.add_assoc, moreWords 25 (by decide), moreWords 17 (by decide)]
  all_goals
    split <;> simp_all (config := { decide := true }) [BitVec.add_assoc, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write]

def zeroPrefix (buffer : ZeroBuffer) : Nat → List Op
  | 0 => []
  | n + 1 => zeroPrefix buffer n ++ buffer.code

theorem zeroPrefix_saves (buffer : ZeroBuffer) (r : Crypto.RISCV64.Reg)
    (keeps : buffer.code.all (fun i => decide (i.destination ≠ some r)) = true)
    (n : Nat) (cpu : CPU) :
    (runRoundCode (zeroPrefix buffer n) cpu).reg r = cpu.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zeroPrefix, runRoundCode_append, runRoundCode_register _ _ _]
    · exact ih
    · exact fun i member => of_decide_eq_true (List.all_eq_true.mp keeps i member)

theorem zero_fragment (buffer : ZeroBuffer) : checkFragment buffer.loopOffset buffer.code = true := by
  cases buffer <;> decide +kernel

theorem zero_prefix (buffer : ZeroBuffer) (base : Addr) (cpu : CPU) (entry : ZeroReady buffer base cpu 0)
    (n : Nat) (within : n ≤ buffer.words) :
    let out := runRoundCode (zeroPrefix buffer n) cpu
    ZeroReady buffer base out n ∧ buffer.address out = buffer.address cpu ∧
      out.mem = writeWords cpu.mem (buffer.address cpu) (fun _ => 0#64) n ∧ AddressPath base cpu (zeroPrefix buffer n) := by
  induction n with
  | zero => exact ⟨entry, rfl, rfl, .nil cpu⟩
  | succ n ih =>
    obtain ⟨ready, address, words, earlier⟩ := ih (by omega)
    obtain ⟨next, kept, stored⟩ := zero_cycle buffer base (runRoundCode (zeroPrefix buffer n) cpu)
      n (by omega) ready
    have start : (runRoundCode (zeroPrefix buffer n) cpu).pc = base + BitVec.ofNat 64 buffer.loopOffset := by
      simpa only [ZeroBuffer.atLoop, if_pos (by omega : n < buffer.words)] using ready.pc
    have path : AddressPath base cpu (zeroPrefix buffer (n + 1)) := earlier.append
      (fragment_path (zero_fragment buffer) start)
    rw [zeroPrefix, runRoundCode_append]
    refine ⟨next, kept.trans address, ?_, path⟩
    simpa only [words, address, writeWords, wordAddress] using stored

end Crypto.Keccak256.RISCV64
