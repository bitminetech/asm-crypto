import Models.P256PointLoadImage
import Proofs.KzgFrFromDigest.Encoding
import Proofs.AES128GHASH.RISCV64.LoadBE
import Proofs.ModularAdd.RISCVReplay
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.P256.PointLoad.RISCV64

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.P256.ModAdd (Words)
open Crypto.Kzg.FrFromDigest (digestWords decodeWord scalar_load_word)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append run_keeps_register)
open AES128GHASH.RV64 (loadBE loadStart loadSuffix LoadRegs read_be_effect)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def loadCoordinate (off : Nat) :=
  loadBE 17 18 31 (BitVec.ofNat 64 off) ++ loadBE 16 18 31 (BitVec.ofNat 64 (off + 8)) ++
  loadBE 15 18 31 (BitVec.ofNat 64 (off + 16)) ++ loadBE 14 18 31 (BitVec.ofNat 64 (off + 24))

theorem coordinate_images :
    checkFragment PointLoadImage.RISCV64.instructions 52 (loadCoordinate 1) = true ∧
    checkFragment PointLoadImage.RISCV64.instructions 430 (loadCoordinate 33) = true := by
  decide +kernel

private theorem wordEffect (s : CPU) (dest : Reg) (off : Addr) (layout : LoadRegs dest 18 31) :
    let out := runDecoded (loadBE dest 18 31 off) s
    out.reg dest = decodeWord s.mem (s.reg 18#5 + off) ∧ out.reg 18#5 = s.reg 18#5 ∧
      out.mem = s.mem ∧ out.pc = s.pc + 74#64 := by
  obtain ⟨word, address, memory, pc⟩ := read_be_effect s dest 18 31 off layout 7
  exact ⟨word.trans (scalar_load_word _ _), address, memory, pc⟩

private theorem wordKeeps (s : CPU) (dest reg : Reg) (off : Addr)
    (apart : dest ≠ reg) (temporary : reg ≠ 31#5) :
    (runDecoded (loadBE dest 18 31 off) s).reg reg = s.reg reg := by
  apply run_keeps_register
  have targets : (loadBE dest 18 31 off).map Op.registerTarget =
      some dest :: (List.replicate 7 [some dest, some 31#5, some dest]).flatten := rfl
  intro op present equal
  have member : some reg ∈ (loadBE dest 18 31 off).map Op.registerTarget :=
    List.mem_map.mpr ⟨op, present, equal⟩
  rw [targets] at member
  simp (config := {decide := true}) [List.replicate_succ, Ne.symm apart, temporary] at member

structure CoordinateEffect (off : Nat) (s t : CPU) : Prop where
  limbs : (⟨t.reg 14#5, t.reg 15#5, t.reg 16#5, t.reg 17#5⟩ : Words) =
    digestWords s.mem (s.reg 18#5 + BitVec.ofNat 64 off)
  pointer : t.reg 18#5 = s.reg 18#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 296#64

theorem coordinate_effect (off : Nat) (s : CPU) : CoordinateEffect off s (runDecoded (loadCoordinate off) s) := by
  let start := BitVec.ofNat 64 off
  let a := runDecoded (loadBE 17 18 31 start) s
  let b := runDecoded (loadBE 16 18 31 (BitVec.ofNat 64 (off + 8))) a
  let c := runDecoded (loadBE 15 18 31 (BitVec.ofNat 64 (off + 16))) b
  let t := runDecoded (loadBE 14 18 31 (BitVec.ofNat 64 (off + 24))) c
  have aEffect := wordEffect s 17 start (by constructor <;> decide)
  have bEffect := wordEffect a 16 (BitVec.ofNat 64 (off + 8)) (by constructor <;> decide)
  have cEffect := wordEffect b 15 (BitVec.ofNat 64 (off + 16)) (by constructor <;> decide)
  have tEffect := wordEffect c 14 (BitVec.ofNat 64 (off + 24)) (by constructor <;> decide)
  have aSource : a.reg 18#5 = s.reg 18#5 := aEffect.2.1
  have bSource : b.reg 18#5 = s.reg 18#5 := bEffect.2.1.trans aSource
  have cSource : c.reg 18#5 = s.reg 18#5 := cEffect.2.1.trans bSource
  have aMemory : a.mem = s.mem := aEffect.2.2.1
  have bMemory : b.mem = s.mem := bEffect.2.2.1.trans aMemory
  have cMemory : c.mem = s.mem := cEffect.2.2.1.trans bMemory
  have first : t.reg 17#5 = decodeWord s.mem (s.reg 18#5 + start) :=
    (wordKeeps c 14 17 _ (by decide) (by decide)).trans
      ((wordKeeps b 15 17 _ (by decide) (by decide)).trans
        ((wordKeeps a 16 17 _ (by decide) (by decide)).trans aEffect.1))
  have second : t.reg 16#5 = decodeWord s.mem (s.reg 18#5 + start + 8#64) := by
    calc
      t.reg 16#5 = c.reg 16#5 := wordKeeps c 14 16 _ (by decide) (by decide)
      _ = b.reg 16#5 := wordKeeps b 15 16 _ (by decide) (by decide)
      _ = decodeWord a.mem (a.reg 18#5 + BitVec.ofNat 64 (off + 8)) := bEffect.1
      _ = _ := by rw [aMemory, aSource, BitVec.ofNat_add, ← BitVec.add_assoc]
  have third : t.reg 15#5 = decodeWord s.mem (s.reg 18#5 + start + 16#64) := by
    calc
      t.reg 15#5 = c.reg 15#5 := wordKeeps c 14 15 _ (by decide) (by decide)
      _ = decodeWord b.mem (b.reg 18#5 + BitVec.ofNat 64 (off + 16)) := cEffect.1
      _ = _ := by rw [bMemory, bSource, BitVec.ofNat_add, ← BitVec.add_assoc]
  have fourth : t.reg 14#5 = decodeWord s.mem (s.reg 18#5 + start + 24#64) := by
    calc
      t.reg 14#5 = decodeWord c.mem (c.reg 18#5 + BitVec.ofNat 64 (off + 24)) := tEffect.1
      _ = _ := by rw [cMemory, cSource, BitVec.ofNat_add, ← BitVec.add_assoc]
  simp only [loadCoordinate, run_append]
  change CoordinateEffect off s t
  refine ⟨?_, tEffect.2.1.trans cSource, tEffect.2.2.1.trans cMemory, ?_⟩
  · simp only [digestWords, first, second, third, fourth, start]
  · rw [show t.pc = c.pc + 74#64 from tEffect.2.2.2, show c.pc = b.pc + 74#64 from cEffect.2.2.2,
      show b.pc = a.pc + 74#64 from bEffect.2.2.2, show a.pc = s.pc + 74#64 from aEffect.2.2.2]
    simp only [BitVec.add_assoc]
    rfl

theorem coordinate_keeps (off : Nat) (s : CPU) (reg : Reg) (not14 : 14#5 ≠ reg)
    (not15 : 15#5 ≠ reg) (not16 : 16#5 ≠ reg) (not17 : 17#5 ≠ reg) (temporary : reg ≠ 31#5) :
    (runDecoded (loadCoordinate off) s).reg reg = s.reg reg := by
  simp only [loadCoordinate, run_append]
  rw [wordKeeps _ 14 reg _ not14 temporary, wordKeeps _ 15 reg _ not15 temporary,
    wordKeeps _ 16 reg _ not16 temporary, wordKeeps _ 17 reg _ not17 temporary]

end Crypto.P256.PointLoad.RISCV64
