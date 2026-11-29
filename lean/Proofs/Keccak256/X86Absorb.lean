import Proofs.Keccak256.X86Permutation
import Proofs.Keccak256.BlockWords
import Proofs.HKDFSHA256.X86ExpandSeedCode

namespace Crypto.Keccak256.X86_64

open X86
open EthLib.Cryptography.Hash.Keccak
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.X86_64 (q_trunc)

def absorbSetup : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩

def indexed (base : GPR) : Ea := { base := some base, index := some .rcx, scale := .s8 }

def absorbBody : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (indexed .rsi)), 4⟩,
   ⟨.bin .xor .q (.mem (indexed .rsp)) (.reg .rax), 4⟩]

def absorbLatch : List Instr :=
  [⟨.un .inc .d (.reg .rcx), 2⟩,
   ⟨.bin .cmp .d (.reg .rcx) (.imm 17#64), 3⟩,
   ⟨.jcc .b 0xfffffffffffffff1#64, 2⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem absorb_decoded :
    [189, 191, 195, 199, 201, 204].map decodeAt =
      ([absorbSetup] ++ absorbBody ++ absorbLatch).map some := by decide +kernel

private theorem runRoundCode_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

def absorbInput (cpu : Cpu) : Val := cpu.regs.get .rsi + cpu.regs.get .rcx * 8#64
def absorbAddress (cpu : Cpu) : Val := cpu.regs.get .rsp + cpu.regs.get .rcx * 8#64

def absorbEffect (cpu : Cpu) : Cpu :=
  let input := cpu.mem.readSize .q (absorbInput cpu)
  let mixed := cpu.mem.readSize .q (absorbAddress cpu) ^^^ input
  let flags := Flags.logic .q mixed cpu.undefBit.1 cpu.flags
  { cpu.undefBit.2 with
    regs := cpu.regs.set .rax input
    mem := cpu.mem.writeSize .q (absorbAddress cpu) mixed
    flags := flags
    rip := cpu.rip + 8#64 }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem absorb_body_effect (cpu : Cpu) (live : cpu.ms = none) :
    runRoundCode absorbBody cpu = absorbEffect cpu := by
  have loaded : X86.step absorbBody[0] cpu =
      { cpu with regs := cpu.regs.set .rax (cpu.mem.readSize .q (absorbInput cpu)), rip := cpu.rip + 4#64 } := by
    simp [absorbBody, indexed, absorbInput, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal, Cpu.setReg,
      Cpu.setRip, Value.writeView, q_trunc]
  change X86.step absorbBody[1] (X86.step absorbBody[0] cpu) = _
  rw [loaded]
  simp (config := { decide := true }) [absorbBody, absorbEffect, X86.step, Cpu.stopped,
    live, indexed, absorbInput, absorbAddress, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Ea.addr, Ea.offset, Scale.toVal,
    Cpu.setFlags, Cpu.setRip, Value.writeView, q_trunc, BitVec.add_assoc, Regs.get_set_ne, Cpu.undefBit]

private theorem absorb_counter (n : Nat) (limit : n < 17) :
    let v := BitVec.ofNat 64 n
    let next := BitVec.ofNat 64 (n + 1)
    Value.trunc .d v = v ∧ Flags.addResult .d v 1#64 = next ∧ Value.trunc .d next = next ∧
      Flags.subCF .d next 17#64 = decide (n + 1 < 17) := by
  interval_cases n <;> decide +kernel

def absorbIncrement (cpu : Cpu) (n : Nat) : Cpu :=
  { cpu with
    regs := cpu.regs.set .rcx (BitVec.ofNat 64 (n + 1))
    flags := Flags.sub .d (BitVec.ofNat 64 (n + 1)) 17#64 (Flags.inc .d (BitVec.ofNat 64 n) cpu.flags)
    rip := cpu.rip + 5#64 }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem absorb_jump (cpu : Cpu) (base : Val) (n : Nat) (limit : n < 17)
    (live : cpu.ms = none) (pc : cpu.rip = base + 0xc7#64)
    (count : cpu.regs.get .rcx = BitVec.ofNat 64 n) (target : canonical (base + 0xbf#64) = true) :
    runRoundCode absorbLatch cpu =
      (absorbIncrement cpu n).setRip (base + (if n + 1 < 17 then 0xbf else 0xce)) := by
  obtain ⟨width, increment, nextWidth, carry⟩ := absorb_counter n limit
  let before := absorbIncrement cpu n
  have latched : runRoundCode (absorbLatch.take 2) cpu = before := by
    change X86.step ⟨.bin .cmp .d (.reg .rcx) (.imm 17#64), 3⟩
      (X86.step ⟨.un .inc .d (.reg .rcx), 2⟩ cpu) = _
    rw [X86.step_inc_reg _ _ live, X86.step_cmp_reg_imm]
    · have limitWidth : Value.trunc .d 17#64 = 17#64 := rfl
      simp (config := { decide := true }) [limitWidth, Cpu.getReg, Value.writeView, absorbIncrement, before, count,
        width, nextWidth, increment, BitVec.add_assoc]
    · exact live
  have takeBranch : before.rip + 2#64 + 0xfffffffffffffff1#64 = base + 0xbf#64 := by
    change cpu.rip + 5#64 + 2#64 + 0xfffffffffffffff1#64 = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have finish : before.rip + 2#64 = base + 0xce#64 := by
    change cpu.rip + 5#64 + 2#64 = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have condition : Cc.b.eval before.flags = decide (n + 1 < 17) := carry
  have executed : runRoundCode absorbLatch cpu =
      X86.step absorbLatch[2] (runRoundCode (absorbLatch.take 2) cpu) := rfl
  have beforeLive : before.ms = none := live
  rw [executed, latched]
  change X86.step ⟨.jcc .b 0xfffffffffffffff1#64, 2⟩ before = _
  rw [X86.step_jcc _ _ beforeLive (fun _ => by rw [takeBranch]; exact target), condition, takeBranch, finish]
  by_cases more : n + 1 < 17 <;> simp [more, Cpu.setRip, before]

def absorbCycle : List Instr := absorbBody ++ absorbLatch

theorem absorb_cycle (base : Val) (cpu : Cpu) (n : Nat) (limit : n < 17) (live : cpu.ms = none)
    (pc : cpu.rip = base + 0xbf#64) (count : cpu.regs.get .rcx = BitVec.ofNat 64 n)
    (target : canonical (base + 0xbf#64) = true) :
    runRoundCode absorbCycle cpu =
      (absorbIncrement (absorbEffect cpu) n).setRip (base + (if n + 1 < 17 then 0xbf else 0xce)) := by
  have middlePc : (absorbEffect cpu).rip = base + 0xc7#64 := by
    change cpu.rip + 8#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have middleLive : (absorbEffect cpu).ms = none := live
  have middleCount : (absorbEffect cpu).regs.get .rcx = BitVec.ofNat 64 n := by
    simpa (config := { decide := true }) [absorbEffect, Regs.get_set_ne] using count
  rw [absorbCycle, runRoundCode_append, absorb_body_effect _ live,
    absorb_jump _ _ _ limit middleLive middlePc middleCount target]

def absorbPrefix : Nat → List Instr
  | 0 => []
  | n + 1 => absorbPrefix n ++ absorbCycle

set_option maxRecDepth 32768 in
set_option maxHeartbeats 19000000 in
theorem absorb_fragment : checkFragment 0xbf absorbCycle = true := by decide +kernel

structure Absorbed (base : Val) (cpu out : Cpu) (n : Nat) : Prop where
  pc : out.rip = base + (if n < 17 then 0xbf else 0xce)
  index : out.regs.get .rcx = BitVec.ofNat 64 n
  live : out.ms = none
  direction : out.flags.df = cpu.flags.df
  stack : out.regs.get .rsp = cpu.regs.get .rsp
  source : out.regs.get .rsi = cpu.regs.get .rsi
  lanes : ∀ i < 25, out.mem.readSize .q (wordAddress (cpu.regs.get .rsp) i) =
    cpu.mem.readSize .q (wordAddress (cpu.regs.get .rsp) i) ^^^
      (if i < n then cpu.mem.readSize .q (wordAddress (cpu.regs.get .rsi) i) else 0#64)
  outside : ∀ p, 8 * n ≤ (p - cpu.regs.get .rsp).toNat →
    (byteView out.mem).cells p = (byteView cpu.mem).cells p
  path : AddressPath base cpu (absorbPrefix n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem absorb_prefix (base : Val) (cpu : Cpu) (pc : cpu.rip = base + 0xbf#64)
    (index : cpu.regs.get .rcx = 0#64) (live : cpu.ms = none)
    (target : canonical (base + 0xbf#64) = true)
    (separated : ∀ i < 17, ∀ k : Fin 8,
      136 ≤ (wordAddress (cpu.regs.get .rsi) i + BitVec.ofNat 64 k.val - cpu.regs.get .rsp).toNat)
    (n : Nat) (within : n ≤ 17) :
    Absorbed base cpu (runRoundCode (absorbPrefix n) cpu) n := by
  induction n with
  | zero =>
    refine ⟨pc, index, live, rfl, rfl, rfl, ?_, fun _ _ => rfl, .nil cpu⟩
    intro i _
    simp [runRoundCode, absorbPrefix]
  | succ n ih =>
    let middle := runRoundCode (absorbPrefix n) cpu
    have old : Absorbed base cpu middle n := ih (by omega)
    have atBody : middle.rip = base + 0xbf#64 := by simpa [show n < 17 by omega] using old.pc
    have cycle := absorb_cycle base middle n (by omega) old.live atBody old.index target
    let destination := wordAddress (cpu.regs.get .rsp) n
    let source := wordAddress (cpu.regs.get .rsi) n
    have scale : BitVec.ofNat 64 n * 8#64 = BitVec.ofNat 64 (8 * n) := by
      rw [Nat.mul_comm, BitVec.ofNat_mul]
    have atDestination : absorbAddress middle = destination := by
      rw [absorbAddress, old.stack, old.index, scale]
      rfl
    have atSource : absorbInput middle = source := by
      rw [absorbInput, old.source, old.index, scale]
      rfl
    have sourceValue : middle.mem.readSize .q source = cpu.mem.readSize .q source := by
      rw [byteView_read64, byteView_read64]
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro k
      exact old.outside _ (Nat.le_trans (by omega : 8 * n ≤ 136) (separated n (by omega) k))
    have destValue : middle.mem.readSize .q destination = cpu.mem.readSize .q destination := by
      simpa [destination] using old.lanes n (by omega)
    let after := runRoundCode absorbCycle middle
    have memory : byteView after.mem =
        (byteView middle.mem).write64 destination (cpu.mem.readSize .q destination ^^^ cpu.mem.readSize .q source) := by
      change byteView (runRoundCode absorbCycle middle).mem = _
      rw [cycle]
      change byteView (middle.mem.writeSize .q (absorbAddress middle)
        (middle.mem.readSize .q (absorbAddress middle) ^^^ middle.mem.readSize .q (absorbInput middle))) = _
      rw [byteView_write64, atDestination, atSource, destValue, sourceValue]
    have outLive : after.ms = none := by
      change (runRoundCode absorbCycle middle).ms = _
      rw [cycle]
      exact old.live
    have path : AddressPath base cpu (absorbPrefix (n + 1)) :=
      old.path.append (fragment_path absorb_fragment atBody outLive)
    simp only [absorbPrefix, runRoundCode_append]
    change Absorbed base cpu after (n + 1)
    refine ⟨?_, ?_, outLive, ?_, ?_, ?_, ?_, ?_, path⟩
    · change (runRoundCode absorbCycle middle).rip = _
      rw [cycle]
      rfl
    · change (runRoundCode absorbCycle middle).regs.get .rcx = _
      rw [cycle]
      simp [absorbIncrement]
    · change (runRoundCode absorbCycle middle).flags.df = _
      rw [cycle]
      exact old.direction
    · change (runRoundCode absorbCycle middle).regs.get .rsp = _
      rw [cycle]
      simpa (config := { decide := true }) [absorbIncrement, absorbEffect, Regs.get_set_ne] using old.stack
    · change (runRoundCode absorbCycle middle).regs.get .rsi = _
      rw [cycle]
      simpa (config := { decide := true }) [absorbIncrement, absorbEffect, Regs.get_set_ne] using old.source
    · intro i bound
      rw [byteView_read64, memory]
      change ((byteView middle.mem).write64 (wordAddress (cpu.regs.get .rsp) n) _).read64 _ = _
      rw [readWord_write_word _ _ _ (by omega : i < 50) (by omega : n < 50)]
      by_cases last : i = n
      · subst i
        simp [destination, source]
      · rw [if_neg last, ← byteView_read64, old.lanes i bound]
        by_cases earlier : i < n
        · rw [if_pos earlier, if_pos (by omega : i < n + 1)]
        · rw [if_neg earlier, if_neg (by omega : ¬i < n + 1)]
    · intro p outside
      rw [memory]
      exact (Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
        (outside_word_of_distance (by omega : n < 2^61) outside)).trans (old.outside p (by omega))

theorem absorb_state (base : Val) (cpu out : Cpu) (effect : Absorbed base cpu out 17)
    (input : Nat → UInt64)
    (read : ∀ i < 17, cpu.mem.readSize .q (wordAddress (cpu.regs.get .rsi) i) = (input i).toBitVec) :
    lanes (cpu.regs.get .rsp) out =
      Internal.absorbBlock RATE_256 (lanes (cpu.regs.get .rsp) cpu) (fun atByte => input (atByte / 8)) 0 := by
  unfold lanes
  apply absorb_words
  intro i inside
  apply UInt64.toBitVec_inj.mp
  simp only [readWord, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_xor, effect.lanes i inside]
  by_cases used : i < 17
  · simp only [if_pos used, read i used, Nat.zero_add, show (8 * i) / 8 = i by omega]
  · simp [used]

end Crypto.Keccak256.X86_64
