import Proofs.Ed25519PublicKey.X86ExpandImages
import Proofs.Ed25519PublicKey.PruningBytes
import Proofs.SHA512Block.X86BlockReplay

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Ed25519.PublicKey (prunedBytes pruneByte)

def clampOutput (s : Cpu) := s.regs.get .rbx
def clampedMemory (s : Cpu) : Mem :=
  let out := clampOutput s
  let lower := s.mem.write out (s.mem.read out &&& 248#8)
  let last := s.mem.read (out + 31#64) &&& 127#8
  (lower.write (out + 31#64) last).write (out + 31#64) (last ||| 64#8)

private theorem clampLow_effect (s : Cpu) (live : s.ms = none) :
    let out := step clampLow s
    out.mem = s.mem.write (clampOutput s) (s.mem.read (clampOutput s) &&& 248#8) ∧
      out.regs = s.regs ∧ out.ms = none := by
  simp [clampLow, atBase, clampOutput, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags,
    Ea.addr, Ea.offset, Mem.readSize, Mem.writeSize, Mem.readN, Mem.writeN, Size.bytes, Size.mask,
    Value.trunc]
  congr 1
  generalize s.mem.read (s.regs.get .rbx) = b
  revert b
  decide +kernel

private theorem clampHighAnd_effect (s : Cpu) (live : s.ms = none) :
    let out := step clampLastAnd s
    out.mem = s.mem.write (clampOutput s + 31#64) (s.mem.read (clampOutput s + 31#64) &&& 127#8) ∧
      out.regs = s.regs ∧ out.ms = none := by
  simp [clampLastAnd, atBase, clampOutput, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags,
    Ea.addr, Ea.offset, Mem.readSize, Mem.writeSize, Mem.readN, Mem.writeN, Size.bytes, Size.mask,
    Value.trunc]
  congr 1
  generalize s.mem.read (s.regs.get .rbx + 31#64) = b
  revert b
  decide +kernel

private theorem clampHighOr_effect (s : Cpu) (live : s.ms = none) :
    let out := step clampLastOr s
    out.mem = s.mem.write (clampOutput s + 31#64) (s.mem.read (clampOutput s + 31#64) ||| 64#8) ∧
      out.regs = s.regs ∧ out.ms = none := by
  simp [clampLastOr, atBase, clampOutput, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags,
    Ea.addr, Ea.offset, Mem.readSize, Mem.writeSize, Mem.readN, Mem.writeN, Size.bytes, Size.mask,
    Value.trunc]
  congr 1
  generalize s.mem.read (s.regs.get .rbx + 31#64) = b
  revert b
  decide +kernel

private theorem clampLoAddress (p : Val) (i : Fin 32) :
    p + BitVec.ofNat 64 i.val = p ↔ i.val = 0 := by
  have eq : p + BitVec.ofNat 64 i.val = p ↔ BitVec.ofNat 64 i.val = 0#64 := by
    simpa using BitVec.add_right_inj (x := BitVec.ofNat 64 i.val) (y := 0#64) p
  exact eq.trans ((show ∀ j : Fin 32, (BitVec.ofNat 64 j.val = 0#64) ↔ j.val = 0 by decide +kernel) i)

private theorem clampHiAddress (p : Val) (i : Fin 32) :
    p + BitVec.ofNat 64 i.val = p + 31#64 ↔ i.val = 31 := by
  rw [BitVec.add_right_inj]
  exact (show ∀ j : Fin 32, (BitVec.ofNat 64 j.val = 31#64) ↔ j.val = 31 by decide +kernel) i

structure ClampView (s out : Cpu) : Prop where
  memory : out.mem = clampedMemory s
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none

theorem clamp_effect (s : Cpu) (live : s.ms = none) : ClampView s (run expandClamp s) := by
  let a := step clampLow s
  let b := step clampLastAnd a
  let c := step clampLastOr b
  have ho := clampLow_effect s live
  have ha := clampHighAnd_effect a ho.2.2
  have hb := clampHighOr_effect b ha.2.2
  have memA : a.mem = _ := ho.1
  have regsA : a.regs = s.regs := ho.2.1
  have regsB : b.regs = a.regs := ha.2.1
  have outA : clampOutput a = clampOutput s := congrArg (·.get .rbx) regsA
  have outB : clampOutput b = clampOutput a := congrArg (·.get .rbx) regsB
  have apart : clampOutput s + 31#64 ≠ clampOutput s := by
    exact fun eq => (by decide : (31 : Nat) ≠ 0) ((clampLoAddress (clampOutput s) ⟨31, by decide⟩).mp eq)
  change ClampView s c
  refine ⟨?_, ?_, hb.2.2⟩
  · rw [show c.mem = _ from hb.1, show b.mem = _ from ha.1, outB, outA, Mem.read_write_same,
      memA, Mem.read_write_ne _ _ _ _ apart]
    rfl
  · exact congrArg (·.get .rsp) (hb.2.1.trans (regsB.trans regsA))

theorem clamp_reference (s : Cpu) (live : s.ms = none) (digest : Vector UInt8 64)
    (hash : ∀ i : Fin 64, s.mem.read (clampOutput s + BitVec.ofNat 64 i.val) = digest[i.val].toBitVec)
    (i : Fin 32) :
    (run expandClamp s).mem.read (clampOutput s + BitVec.ofNat 64 i.val) = (prunedBytes digest)[i.val].toBitVec := by
  have word := hash (i.castLE (by decide : 32 ≤ 64))
  have start : s.mem.read (clampOutput s) = digest[0].toBitVec := by simpa using hash ⟨0, by decide⟩
  have tail : s.mem.read (clampOutput s + 31#64) = digest[31].toBitVec := hash ⟨31, by decide⟩
  rw [(clamp_effect s live).memory, clampedMemory]
  simp only [prunedBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, digestLowerHalf, pruneByte]
  by_cases first : i.val = 0
  · have low := (clampLoAddress (clampOutput s) i).mpr first
    have far : clampOutput s ≠ clampOutput s + 31#64 := by
      intro e
      exact (by decide : (31 : Nat) ≠ 0) ((clampLoAddress (clampOutput s) ⟨31, by decide⟩).mp e.symm)
    rw [low, Mem.read_write_ne _ _ _ _ far, Mem.read_write_ne _ _ _ _ far, Mem.read_write_same, start]
    simp [first]
  · by_cases last : i.val = 31
    · rw [(clampHiAddress (clampOutput s) i).mpr last, Mem.read_write_same, tail]
      simp [last]
    · rw [Mem.read_write_ne _ _ _ _ (fun e => last ((clampHiAddress (clampOutput s) i).mp e)),
        Mem.read_write_ne _ _ _ _ (fun e => last ((clampHiAddress (clampOutput s) i).mp e)),
        Mem.read_write_ne _ _ _ _ (fun e => first ((clampLoAddress (clampOutput s) i).mp e))]
      simp only [first, last, if_false]
      rw [getElem!_pos digest i.val (by have := i.isLt; omega)]
      exact word

end Crypto.Ed25519.PublicKey.X86_64
