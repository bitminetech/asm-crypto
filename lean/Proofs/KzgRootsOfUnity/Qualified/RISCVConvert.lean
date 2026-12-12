import Proofs.KzgRootsOfUnity.Qualified.RISCVGenerateInvoke
import Proofs.KzgFrFromU64.RISCVResult

import Proofs.KzgFrFromU64.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement)
open Crypto.Kzg.FrFromU64.RISCV64 (inputValue outputRegion finished native_path serial_value result_words savedReg)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)

private theorem read_after_store (m : Arm64.Memory) (p v : Addr) :
    (m.write64 p v).read64 p = v := by
  unfold Arm64.Memory.read64
  have digit (i : Fin 8) := Crypto.ARM64.Imported.write64_byte m p v i
  rw [digit ⟨0, by decide⟩, digit ⟨1, by decide⟩, digit ⟨2, by decide⟩, digit ⟨3, by decide⟩,
    digit ⟨4, by decide⟩, digit ⟨5, by decide⟩, digit ⟨6, by decide⟩, digit ⟨7, by decide⟩]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat' first
    | rw [BitVec.getLsbD_append]
    | rw [BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp (config := { decide := true })

private theorem generator_value : Crypto.Kzg.FrFromU64.referenceValue 7#64 = FrInverse.encodeValue generator := by
  decide +kernel

structure Converted (base : Addr) (entry before out : CPU) : Prop where
  trace : ∃ events : List (List Access), events.length ≤ Crypto.Kzg.FrFromU64.RISCV64.stepBound ∧ LinkedReplay base before events out
  nativeTrace : ∃ (child : Crypto.Kzg.FrFromU64.RISCV64.Invocation (fromU64Base base)), ∃ (a b d : List (List Access)),
    child.cpu = before ∧ Crypto.Kzg.FrFromU64.RISCV64.Path child a b d ∧ LinkedReplay base before (a ++ b ++ d) out
  pc : out.pc = base + 0x8e#64
  sp : out.reg 2#5 = locals entry
  output : out.reg 9#5 = entry.reg 11#5
  orderReg : out.reg 18#5 = before.reg 18#5
  frame : ∀ p, ¬(regionSlice (stackArea entry) 64 224).Contains p →
    ¬(element (entry.reg 11#5) 0).Contains p → out.mem.cells p = before.mem.cells p
  encoded : (readLimbs out.mem (entry.reg 11#5)).value = FrInverse.encodeValue generator

theorem run_generator {base : Addr} {entry before : CPU} {order : Nat}
    (c : ScopedInvocation base entry order) (ready : Prepared base entry before order) :
    ∃ out, Converted base entry before out := by
  obtain ⟨child, rfl⟩ := generator_invocation c ready
  obtain ⟨words, serial⟩ := child.native_mul
  obtain ⟨head, body, tail, run⟩ := native_path child words serial
  obtain ⟨_, _, prepared⟩ := ready.path
  have generatorPlace := generator_multiply_base base
  have middle := of_product ((prepared.append (of_generator run.wrapper)).keeps_code c.code)
    (generatorPlace ▸ run.inner)
  have whole := ((of_generator run.wrapper).append middle).append (of_generator run.tail)
  have input : inputValue child.cpu = 7#64 := by
    unfold inputValue
    rw [ready.source]
    obtain ⟨w, memory⟩ := ready.memory
    rw [memory]
    exact read_after_store _ _ _
  have result := result_words child serial (BorrowAgreement.refl _ _)
  have wordsValue : words.value = FrInverse.encodeValue generator := by
    have bytes := serial_value child words serial
    change EthLib.Base.ByteOrder.toLE 32 words.value = Crypto.Kzg.FrFromU64.referenceBytes (inputValue child.cpu) at bytes
    rw [input] at bytes
    have native := congrArg ofLE bytes
    change ofLE (EthLib.Base.ByteOrder.toLE 32 words.value) =
      ofLE (EthLib.Base.ByteOrder.toLE 32 (Crypto.Kzg.FrFromU64.referenceValue 7#64)) at native
    have bound : FrInverse.encodeValue generator < 256 ^ 32 :=
      (FrInverse.encoded_canonical generator).trans (by decide +kernel)
    have fit : words.value < 256 ^ 32 := words.value_lt
    have low : ofLE (EthLib.Base.ByteOrder.toLE 32 words.value) = words.value :=
      (ofLE_toLE _ _).trans (Nat.mod_eq_of_lt fit)
    have high : ofLE (EthLib.Base.ByteOrder.toLE 32 (Crypto.Kzg.FrFromU64.referenceValue 7#64)) =
        FrInverse.encodeValue generator := by
      rw [ofLE_toLE, generator_value]
      exact Nat.mod_eq_of_lt bound
    exact low.symm.trans (native.trans high)
  have same9 := child.saved words serial (⟨2, by decide⟩ : Fin 13)
  have same18 := child.saved words serial (⟨3, by decide⟩ : Fin 13)
  refine ⟨finished child.cpu, ⟨⟨_, by simp only [List.length_append, run.wrapper.event_count, run.inner.event_count, run.tail.event_count,
      Crypto.Kzg.FrFromU64.RISCV64.stepBound, Nat.le_refl], whole⟩, ⟨child, head, body, tail, rfl, run, whole⟩, (child.return_pc words serial).trans ready.link,
    (child.finished_sp words serial).trans ready.stack, same9.trans ready.output, same18, ?_, ?_⟩⟩
  · intro p offStack offDest
    have framePlace : Crypto.Kzg.FrFromU64.RISCV64.stackRegion child.cpu =
        regionSlice (stackArea entry) 64 224 := by
      change (⟨child.cpu.reg 2#5 - 224#64, 224⟩ : Region) = _
      rw [ready.stack]
      exact generator_stack_slice entry
    have offChild : ¬(Crypto.Kzg.FrFromU64.RISCV64.stackRegion child.cpu).Contains p := by
      rwa [framePlace]
    have outPlace : Crypto.Kzg.FrFromU64.RISCV64.outputRegion child.cpu = element (entry.reg 11#5) 0 := by
      change (⟨child.cpu.reg 11#5, 32⟩ : Region) = _
      rw [ready.dest]
      simp [element, Crypto.Kzg.RootsOfUnity.outputRegion, regionSlice]
    have outside : ¬(Crypto.Kzg.FrFromU64.RISCV64.outputRegion child.cpu).Contains p := by
      rwa [outPlace]
    have prepared := Crypto.Kzg.FrFromU64.RISCV64.prepared child
    have dst : (Crypto.Kzg.FrFromU64.RISCV64.called child.cpu).reg 12 =
        (Crypto.Kzg.FrFromU64.RISCV64.outputRegion child.cpu).base := prepared.output
    rw [child.finished_memory, serial.memory, Crypto.P256.ModAdd.RISCV64.writeLimbs, dst]
    have outputDelta := caller_outside_delta _ child.outputValid p outside
    have innerFrame := Crypto.Kzg.FrMul.RISCV64.save_outside (Crypto.Kzg.FrFromU64.RISCV64.called child.cpu)
      child.nested_region.1 p (fun h => offChild (child.nested_region.2 p h))
    have localOff : ¬(Crypto.Kzg.FrFromU64.RISCV64.localRegion child.cpu).Contains p :=
      fun h => offChild (child.local_region.2 p h)
    exact (writeWords_outside _ _ _ 4 p outputDelta).trans
      (innerFrame.trans (prepared.outside p (caller_outside_delta _ child.local_region.1 p localOff)))
  · change readLimbs _ (child.cpu.reg 11#5) = _ at result
    rw [ready.dest] at result
    exact (congrArg Crypto.P256.ModAdd.Words.value result).trans wordsValue

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
