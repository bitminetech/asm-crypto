import Proofs.AES128GHASH.RISCV64.Encoding
import Proofs.AES128GHASH.RISCV64.LoadFrame
import Proofs.AES128GHASH.RISCV64.Control
import Proofs.AES128GHASH.RISCV64.Stack

open AES128GHASH.Image

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open EthLib.Base.ByteOrder (ofBE)

def loadPair (hi lo base : Reg) : List Op := loadBE hi base 31 0 ++ loadBE lo base 31 8

def enterCode : List Op := ((stackEnter ++ loadPair 14 15 10) ++ loadPair 16 17 11) ++ reductionSetup

theorem enter_code_decodes :
    ((riscv64.filter fun (off, _) => off < 0x132).map Prod.snd).mapM decodeChunk =
      some enterCode := by decide +kernel

private theorem run_append (s : CPU) (a b : List Op) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  simp only [runDecoded, List.foldl_append]

theorem load_pair_effect (s : CPU) (hi lo base : Reg) (layout1 : LoadRegs hi base 31#5)
    (layout2 : LoadRegs lo base 31#5) (distinct : hi ≠ lo) :
    let out := runDecoded (loadPair hi lo base) s
    out.reg hi = BitVec.ofNat 64 (ofBE (octets s.mem (s.reg base) 8)) ∧
    out.reg lo = BitVec.ofNat 64 (ofBE (octets s.mem (s.reg base + 8#64) 8)) ∧
    out.mem = s.mem ∧ out.pc = s.pc + 148#64 := by
  simp only [loadPair, run_append]
  let middle := runDecoded (loadBE hi base 31 0) s
  let out := runDecoded (loadBE lo base 31 8) middle
  obtain ⟨firstValue, baseFixed, firstMem, firstPC⟩ := read_be_effect s hi base 31 0 layout1 7
  obtain ⟨secondValue, _, secondMem, secondPC⟩ := read_be_effect middle lo base 31 8 layout2 7
  have first : middle.reg hi = BitVec.ofNat 64 (ofBE (octets s.mem (s.reg base) 8)) := by
    have compute : middle.reg hi = readBE s.mem (s.reg base + 0#64) 7 := firstValue
    rw [BitVec.add_zero] at compute
    exact compute.trans (read_be_ethlib _ _ _)
  have firstPointer : middle.reg base = s.reg base := baseFixed
  have firstMemory : middle.mem = s.mem := firstMem
  have midPC : middle.pc = s.pc + 74#64 := firstPC
  have finalPC : out.pc = middle.pc + 74#64 := secondPC
  have low : out.reg lo = readBE middle.mem (middle.reg base + 8#64) 7 := secondValue
  rw [firstPointer, firstMemory] at low
  refine ⟨(load_be_keeps middle lo base 31#5 hi 8 distinct layout1.dstTemp).trans first,
    low.trans (read_be_ethlib _ _ _), secondMem.trans firstMem, ?_⟩
  rw [finalPC, midPC, BitVec.add_assoc]
  rfl

#print axioms enter_code_decodes
#print axioms load_pair_effect
end AES128GHASH.RV64
