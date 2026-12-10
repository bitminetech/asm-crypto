import Proofs.BlsFpPow.RISCVStandardDigitBranch
import Proofs.BlsFpPow.RISCVStandardSeedValue

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute examine examine_effect exponentAddress)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement OperandMemory)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul (limbs)
open Crypto.Keccak256 (byteLength)

def wordIndex : List Op :=
  [.core (scalar (.srli 5 19 4) 4), .core (scalar (.slli 5 5 3) 2), .core (scalar (.add 5 5 18) 2)]

def wordLoad : Op := .core (scalar (.load .double 5 5 0) 4)

def lowDigit : List Op :=
  [.core (scalar (.slli 6 19 2) 4), .shiftNibble, .core (scalar (.andi 21 5 15) 4)]

theorem examine_parts : examine = (wordIndex ++ [wordLoad]) ++ lowDigit := rfl

theorem index_linear : ∀ op ∈ wordIndex, FetchLinear op := by
  intro op h
  simp only [wordIndex, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

theorem digit_linear : ∀ op ∈ lowDigit, FetchLinear op := by
  intro op h
  simp only [lowDigit, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

theorem index_fields (s : CPU) (i : Fin 96) (index : s.reg 19 = BitVec.ofNat 64 i.val) :
    let ready := execute wordIndex s
    ready.reg 5#5 = exponentAddress s i.val ∧ ready.pc = s.pc + 8#64 ∧ ready.mem = s.mem := by
  have offsets : ∀ j : Fin 96, (BitVec.ofNat 64 j.val >>> 4) <<< 3 = BitVec.ofNat 64 (8 * (j.val / 16)) := by
    decide +kernel
  constructor
  · simp (config := {decide := true}) [wordIndex, execute, Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg, Vector.getElem_set]
    have idx : s.regs[19] = BitVec.ofNat 64 i.val := index
    rw [idx, offsets]
    unfold exponentAddress
    exact BitVec.add_comm _ _
  · exact ⟨by change s.pc + 4#64 + 2#64 + 2#64 = _; simp only [BitVec.add_assoc]; rfl, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem digit_path {base : Addr} (c : Invocation base) (site : DigitSite) {s : CPU}
    (frame : CallerFrame c s) (i : Fin 96) (index : s.reg 19 = BitVec.ofNat 64 i.val)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (code : Code base s)
    (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    Serial base s (observations site.inspection s) (site.out s) := by
  let atLoad := execute wordIndex s
  let afterLoad := wordLoad.step atLoad
  let ready := execute examine s
  have checked := site.layout
  have head := fetch_linear c wordIndex site.offset s pc checked.2.1
    (by change site.offset + 8 ≤ _; have := checked.2.2; omega) place index_linear
  obtain ⟨pointer, movedPC, memory⟩ := index_fields s i index
  have atLoadPC : atLoad.pc = base + BitVec.ofNat 64 (site.offset + 8) := by
    rw [movedPC, pc, BitVec.add_assoc]
    change base + (BitVec.ofNat 64 site.offset + BitVec.ofNat 64 8) = _
    rw [← BitVec.ofNat_add]
  have atLoadPlace : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base atLoad.mem := memory.symm ▸ place
  have fetch := fetch_permission atLoadPlace atLoadPC c.codeAligned (by have := checked.2.1; omega)
    (by have := checked.2.2; omega : site.offset + 8 + 4 ≤ _)
  have range : 8 * (i.val / 16) + 8 ≤ (exponentArea c.cpu).bytes := by
    change _ ≤ 48
    have := i.isLt
    omega
  have canRead := c.exponent.readable _ _ (fun p h => frame.work.reads p 1 (c.readableExponent p h))
    (8 * (i.val / 16)) (by omega) range
  have word : OperandMemory atLoad (wordLoad.accesses atLoad) := by
    change OperandMemory atLoad [.fetch atLoad.pc 4, .read (atLoad.reg 5#5 + 0#64) .double]
    rw [BitVec.add_zero, pointer, exponentAddress]
    have exp : s.reg 18 = (exponentArea c.cpu).base := frame.exponent
    rw [exp]
    exact fetch_load fetch (memory.symm ▸ canRead.1) canRead.2
  have afterPC : afterLoad.pc = base + BitVec.ofNat 64 (site.offset + 12) := by
    change atLoad.pc + 4#64 = _
    rw [atLoadPC, BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (site.offset + 8) + BitVec.ofNat 64 4) = _
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  have afterPlace : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base afterLoad.mem := atLoadPlace
  have small := fetch_linear c lowDigit (site.offset + 12) afterLoad afterPC
    (by have := checked.2.1; omega) (by change site.offset + 12 + 12 ≤ _; have := checked.2.2; omega)
    afterPlace digit_linear
  have readyPC : ready.pc = base + BitVec.ofNat 64 (site.offset + 24) := by
    change afterLoad.pc + 4#64 + 4#64 + 4#64 = _
    rw [afterPC]
    simp only [BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (site.offset + 12) + BitVec.ofNat 64 12) = _
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  have readyPlace : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base ready.mem := afterPlace
  have jumped := fetch_one c readyPC (by have := checked.2.1; omega)
    (by change site.offset + 24 + 4 ≤ _; have := checked.2.2; omega) readyPlace site.branch_fetch
  have headGrants : operandsAllowed base (wordIndex ++ [wordLoad]) site.offset s :=
    operands_append base wordIndex [wordLoad] site.offset s ⟨head, atLoadPC, word, trivial⟩
  have inspect : operandsAllowed base examine site.offset s := by
    rw [examine_parts]
    exact operands_append base (wordIndex ++ [wordLoad]) lowDigit site.offset s ⟨headGrants, small⟩
  have all : operandsAllowed base site.inspection site.offset s :=
    operands_append base examine [site.branch] site.offset s ⟨inspect, readyPC, jumped, trivial⟩
  have path := checked_fragment checked.1 code place all
  exact path

end Crypto.BlsFpPow.RISCV64.Standard
