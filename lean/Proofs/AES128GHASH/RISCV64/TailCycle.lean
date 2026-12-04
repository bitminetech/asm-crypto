import Proofs.AES128GHASH.RISCV64.Pad
import Proofs.AES128GHASH.RISCV64.FullLoop

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Reg Memory)
open EthLib.Base.ByteOrder (ofBE)

theorem tail_guard_effect (s : CPU) (positive : 0 < (count s).toNat) (short : (count s).toNat < 16) :
    let out := guarded s
    out.pc = s.pc + 10#64 ∧ out.mem = s.mem ∧ ∀ r : Reg, r ≠ 5#5 → out.reg r = s.reg r := by
  have nonzero : count s ≠ 0#64 := by
    intro eq
    rw [eq] at positive
    simp at positive
  unfold guarded
  rw [empty_gate_effect, if_neg nonzero]
  let tested := ({s with pc := s.pc + 4#64} : CPU)
  have sameCount : count tested = count s := rfl
  rw [full_gate_effect]
  change ({tested.put 5#5 16#64 with pc := if 16 ≤ (count tested).toNat then tested.pc + 38#64 else tested.pc + 6#64} :
    CPU).pc = _ ∧ _
  rw [sameCount, if_neg (Nat.not_le.mpr short)]
  refine ⟨?_, rfl, ?_⟩
  · change s.pc + 4#64 + 6#64 = s.pc + 10#64
    rw [BitVec.add_assoc]
    rfl
  · intro r kept
    change (tested.put 5#5 16#64).reg r = s.reg r
    have restored : tested.reg r = s.reg r := rfl
    by_cases zero : r = (0 : Reg)
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [Crypto.RISCV64.reg_put, if_neg zero, if_neg kept, restored]

def paddedSource (s : CPU) (off length : Nat) : List UInt8 :=
  (List.range 8).map fun i =>
    if off + i < length then UInt8.ofBitVec (s.mem.read8 (s.reg 12#5 + BitVec.ofNat 64 (off + i))) else 0

def paddedBlock (s : CPU) (length : Nat) : Limbs :=
  ⟨BitVec.ofNat 64 (ofBE (paddedSource s 0 length)), BitVec.ofNat 64 (ofBE (paddedSource s 8 length))⟩

private theorem padded_reads {s out : CPU} {length : Nat} (modeled : Padded s out length) (off : Nat)
    (fits : off + 8 ≤ 16) :
    octets out.mem (s.reg 2#5 + BitVec.ofNat 64 off) 8 = paddedSource s off length := by
  unfold octets paddedSource
  apply List.map_congr_left
  intro i inList
  have iFit := List.mem_range.mp inList
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, modeled.scratch (off + i) (by omega)]
  split <;> rfl

def runTailCycle (s : CPU) (length : Nat) : CPU :=
  runBlock (prepareTail (guarded s) length)

attribute [local irreducible] runBlock prepareTail guarded

set_option maxRecDepth 8192 in
theorem tail_cycle_effect (s : CPU) (length : Nat) (lengthReg : count s = BitVec.ofNat 64 length)
    (positive : 0 < length) (short : length < 16) (constant : hasReduction s)
    (apart : ∀ i < length, 16 ≤ (s.reg 12#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    let out := runTailCycle s length
    (limbsState out).input.pack = mul ((limbsState s).input.pack ^^^ (paddedBlock s length).pack)
      ((Limbs.mk (s.reg 16#5) (s.reg 17#5)).pack) ∧
    out.pc = s.pc ∧ count out = 0#64 ∧
    (∀ p, 16 ≤ (p - s.reg 2#5).toNat → out.mem.cells p = s.mem.cells p) ∧
    ∀ r : Reg, r ∈ headerRegs → out.reg r = s.reg r := by
  let checked := guarded s
  let prepared := prepareTail checked length
  have size : (count s).toNat = length := by
    rw [lengthReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨checkedPC, checkedMem, checkedReg⟩ := tail_guard_effect s
    (by rw [size]; exact positive) (by rw [size]; exact short)
  have checkedStack : checked.reg 2#5 = s.reg 2#5 := checkedReg 2#5 (by decide)
  have checkedSource : checked.reg 12#5 = s.reg 12#5 := checkedReg 12#5 (by decide)
  have padding : Padded checked prepared length :=
    prepare_tail_effect checked length ((checkedReg 13#5 (by decide)).trans lengthReg) positive short
      (by intro i hi; rw [checkedStack, checkedSource]; exact apart i hi)
  have stable (r : Reg) (member : r ∈ tailRegs) : prepared.reg r = s.reg r := by
    have nonTemp : r ≠ 5#5 := by
      intro eq
      subst r
      exact (show ¬(5#5 : Reg) ∈ tailRegs by decide) member
    exact (padding.preserved r member).trans (checkedReg r nonTemp)
  have rolling : (limbsState prepared).input = (limbsState s).input := by
    change Limbs.mk (prepared.reg 14#5) (prepared.reg 15#5) = _
    rw [stable 14#5 (by decide), stable 15#5 (by decide)]
    rfl
  have expected : packedInput prepared = paddedBlock s length := by
    have sameOctets (off : Nat) : paddedSource checked off length = paddedSource s off length := by
      unfold paddedSource
      rw [checkedMem, checkedSource]
    unfold packedInput paddedBlock
    rw [padding.source, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
      padded_reads padding 8 (by decide), sameOctets 8]
    have first := padded_reads padding 0 (by decide)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at first
    rw [first, sameOctets 0]
  have ready : hasReduction prepared := (stable 9#5 (by decide)).trans constant
  obtain ⟨hash, mem, pc⟩ := run_block_effect prepared ready
  have blockLength := (block_cursor prepared).2
  have pcReady : prepared.pc = s.pc + 42#64 := by
    rw [padding.pc, checkedPC, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (limbsState (runBlock prepared)).input.pack = _
    rw [hash, expected, rolling, stable 16#5 (by decide), stable 17#5 (by decide)]
  · change (runBlock prepared).pc = s.pc
    rw [pc, pcReady, BitVec.add_sub_cancel]
  · change (runBlock prepared).reg 13#5 = 0#64
    rw [blockLength, padding.count, BitVec.sub_self]
  · intro p outside
    have outputMemory : (runTailCycle s length).mem = prepared.mem := mem
    have eligible : 16 ≤ (p - checked.reg 2#5).toNat := by rw [checkedStack]; exact outside
    have paddedFrame : prepared.mem.cells p = checked.mem.cells p := padding.frame p eligible
    have guardedFrame : checked.mem.cells p = s.mem.cells p :=
      congrArg (fun m : Memory => m.cells p) checkedMem
    have finished : (runTailCycle s length).mem.cells p = prepared.mem.cells p :=
      congrArg (fun m : Memory => m.cells p) outputMemory
    exact finished.trans (paddedFrame.trans guardedFrame)
  · intro r member
    have subset : headerRegs.all (fun r => decide (r ∈ tailRegs)) = true := by decide +kernel
    exact (block_preserves prepared r member).trans (stable r (of_decide_eq_true (List.all_eq_true.mp subset r member)))

#print axioms tail_cycle_effect
end AES128GHASH.RV64
