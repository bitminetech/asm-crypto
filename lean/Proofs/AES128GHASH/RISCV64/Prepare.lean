import Proofs.AES128GHASH.RISCV64.Encoding
import Proofs.AES128GHASH.RISCV64.LoadFrame
import Proofs.AES128GHASH.RISCV64.Loop

open AES128GHASH.Image

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open EthLib.Base.ByteOrder (ofBE)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def firstLoad := loadBE 5 12 31 0
def secondLoad := loadBE 5 12 31 8
def mixWord (d : Reg) : List Op := [scalar (.xor d d 5) 4]

def initMultiply : List Op :=
  [scalar (.addi 12 12 16) 2, scalar (.addi 13 13 (-16#64)) 2,
   scalar (.addi 6 0 0) 2, scalar (.addi 7 0 0) 2,
   scalar (.add 28 0 16) 2, scalar (.add 29 0 17) 2, scalar (.addi 8 0 128) 4]

def prepareBlock : List Op := (((firstLoad ++ mixWord 14) ++ secondLoad) ++ mixWord 15) ++ initMultiply

theorem prepare_block_decodes :
    ((riscv64.filter fun (off, _) => 0x15c ≤ off && off < 0x208).map Prod.snd).mapM decodeChunk =
      some prepareBlock := by decide +kernel

private theorem run_append (s : CPU) (xs ys : List Op) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  simp only [runDecoded, List.foldl_append]

private theorem mix_effect (s : CPU) (d : Reg) :
    runDecoded (mixWord d) s = {s.put d (s.reg d ^^^ s.reg 5#5) with pc := s.pc + 4#64} := by
  simp [mixWord, scalar, runDecoded, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put]

private theorem read_effect (s : CPU) (off : Crypto.RISCV64.Addr) :
    let out := runDecoded (loadBE 5 12 31 off) s
    out.reg 5#5 = BitVec.ofNat 64 (ofBE (octets s.mem (s.reg 12#5 + off) 8)) ∧
    out.mem = s.mem ∧ out.pc = s.pc + 74#64 := by
  obtain ⟨load, _, memory, pc⟩ := read_be_effect s 5 12 31 off ⟨by decide, by decide, by decide, by decide, by decide⟩ 7
  exact ⟨load.trans (read_be_ethlib _ _ 7), memory, pc⟩

private theorem initialize_effect (s : CPU) :
    let out := runDecoded initMultiply s
    limbsState out = ⟨(limbsState s).input, ⟨0, 0⟩, ⟨s.reg 16#5, s.reg 17#5⟩⟩ ∧
    rounds out = 128#64 ∧ out.pc = s.pc + 16#64 ∧ out.mem = s.mem ∧
    out.reg 9#5 = s.reg 9#5 := by
  simp (config := {decide := true}) [initMultiply, scalar, rounds, limbsState, runDecoded, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

private theorem mix_keeps (s : CPU) (d r : Reg) (different : r ≠ d) :
    (runDecoded (mixWord d) s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op inside
  have same : op = scalar (.xor d d 5) 4 := List.mem_singleton.mp inside
  subst op
  exact fun eq => different (Option.some.inj eq).symm

private theorem mix_writes (s : CPU) (d : Reg) (nonzero : d ≠ 0#5) :
    (runDecoded (mixWord d) s).reg d = s.reg d ^^^ s.reg 5#5 := by
  rw [mix_effect]
  simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, nonzero]

def packedInput (s : CPU) : Limbs :=
  ⟨BitVec.ofNat 64 (ofBE (octets s.mem (s.reg 12#5) 8)),
   BitVec.ofNat 64 (ofBE (octets s.mem (s.reg 12#5 + 8#64) 8))⟩

attribute [local irreducible] runDecoded

set_option maxHeartbeats 2000000 in
theorem prepare_block_effect (s : CPU) :
    let out := runDecoded prepareBlock s
    limbsState out =
      ⟨⟨(limbsState s).input.high ^^^ (packedInput s).high,
        (limbsState s).input.low ^^^ (packedInput s).low⟩,
       ⟨0, 0⟩, ⟨s.reg 16#5, s.reg 17#5⟩⟩ ∧ rounds out = 128#64 ∧
    out.pc = s.pc + 172#64 ∧ out.mem = s.mem ∧ out.reg 9#5 = s.reg 9#5 := by
  let first := runDecoded firstLoad s
  let mixed := runDecoded (mixWord 14) first
  let second := runDecoded secondLoad mixed
  let ready := runDecoded (mixWord 15) second
  have fstKeep (r : Reg) (notD : r ≠ 5#5) (notT : r ≠ 31#5) :
      first.reg r = s.reg r := load_be_keeps s 5 12 31 r 0 notD notT
  have sndKeep (r : Reg) (notD : r ≠ 5#5) (notT : r ≠ 31#5) :
      second.reg r = mixed.reg r := load_be_keeps mixed 5 12 31 r 8 notD notT
  have afterFirst := read_effect s 0
  obtain ⟨high, firstMem, firstPC⟩ := afterFirst
  obtain ⟨low, secondMem, secondPC⟩ := read_effect mixed 8
  have mixPC : mixed.pc = first.pc + 4#64 := congrArg CPU.pc (mix_effect first 14)
  have mixedMem : mixed.mem = first.mem := by
    exact (congrArg CPU.mem (mix_effect first 14#5)).trans rfl
  have readyPC : ready.pc = second.pc + 4#64 := congrArg CPU.pc (mix_effect second 15)
  have readyMem : ready.mem = second.mem := by
    exact (congrArg CPU.mem (mix_effect second 15#5)).trans rfl
  have firstMemory : first.mem = s.mem := firstMem
  have mixedMemory : mixed.mem = s.mem := mixedMem.trans firstMemory
  have firstInput : first.reg 5#5 = (packedInput s).high := by
    change first.reg 5#5 = BitVec.ofNat 64 (ofBE (octets s.mem (s.reg 12#5 + 0#64) 8)) at high
    rw [BitVec.add_zero] at high
    exact high
  have theAddress : mixed.reg 12#5 = s.reg 12#5 :=
    (mix_keeps first 14#5 12#5 (by decide)).trans (fstKeep 12#5 (by decide) (by decide))
  have secondInput : second.reg 5#5 = (packedInput s).low := by
    change second.reg 5#5 = _
    rw [show second.reg 5#5 = _ from low, theAddress, mixedMemory]
    rfl
  have updatedHigh : ready.reg 14#5 = s.reg 14#5 ^^^ (packedInput s).high := by
    rw [show ready.reg 14#5 = second.reg 14#5 from mix_keeps second 15#5 14#5 (by decide),
      sndKeep 14#5 (by decide) (by decide), show mixed.reg 14#5 = _ from mix_writes first 14#5 (by decide),
      fstKeep 14#5 (by decide) (by decide), firstInput]
  have updatedLow : ready.reg 15#5 = s.reg 15#5 ^^^ (packedInput s).low := by
    rw [show ready.reg 15#5 = _ from mix_writes second 15#5 (by decide),
      sndKeep 15#5 (by decide) (by decide), show mixed.reg 15#5 = first.reg 15#5 from mix_keeps first 14#5 15#5 (by decide),
      fstKeep 15#5 (by decide) (by decide), secondInput]
  have readyKeep (r : Reg) (r5 : r ≠ 5#5) (r31 : r ≠ 31#5) (r14 : r ≠ 14#5) (r15 : r ≠ 15#5) :
      ready.reg r = s.reg r :=
    (mix_keeps second 15 r r15).trans ((sndKeep r r5 r31).trans ((mix_keeps first 14 r r14).trans (fstKeep r r5 r31)))
  obtain ⟨state, counter, initPC, initMem, reduction⟩ := initialize_effect ready
  simp only [prepareBlock, run_append]
  change limbsState (runDecoded initMultiply ready) = _ ∧ _
  refine ⟨?_, counter, ?_, initMem.trans (readyMem.trans (secondMem.trans mixedMemory)),
    reduction.trans (readyKeep 9#5 (by decide) (by decide) (by decide) (by decide))⟩
  · rw [state, readyKeep 16#5 (by decide) (by decide) (by decide) (by decide),
      readyKeep 17#5 (by decide) (by decide) (by decide) (by decide)]
    simp only [limbsState, updatedHigh, updatedLow]
  · have addresses : ready.pc = s.pc + 156#64 := by
      rw [readyPC, show second.pc = _ from secondPC, mixPC, show first.pc = _ from firstPC]
      simp [BitVec.add_assoc]
    rw [initPC, addresses, BitVec.add_assoc]
    rfl

#print axioms prepare_block_effect
#print axioms prepare_block_decodes
end AES128GHASH.RV64
