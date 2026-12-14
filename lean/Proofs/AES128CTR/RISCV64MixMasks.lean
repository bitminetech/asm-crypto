import Proofs.AES128CTR.RISCV64TransposeSequence

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Keccak256 (byteLength)

private inductive MaskStep
  | add (value : BitVec 64) (bytes : Nat)
  | shift (amount : BitVec 6)

def mixMaskRegister (i : Fin 11) : Reg :=
  (#v[13#5, 14#5, 15#5, 16#5, 17#5, 8#5, 9#5, 18#5, 19#5, 20#5, 21#5]).get i

def mixMaskValue (i : Fin 11) : BitVec 64 :=
  (#v[0x222022202220222#64, 0x2000200020002000#64, 0x44004400440044#64,
    0x4400440044004400#64, 0x8000800080008#64, 0x8880888088808880#64,
    0x1111111111111111#64, 0x7777777777777777#64, 0x8888888888888888#64,
    0x3333333333333333#64, 0xcccccccccccccccc#64]).get i

private def mixMaskUpper (i : Fin 11) : Nat :=
  (#v[4368, 65537, 272, 272, 65537, 1044752, 4369, 30583, 1017993, 13107, 1035469]).get i

private def mixMaskSteps (i : Fin 11) : List MaskStep :=
  (#v[
    [.add 273 4, .shift 16, .add 273 4, .shift 17, .add 546 4],
    [.shift 4, .add 1 2, .shift 16, .add 1 2, .shift 13],
    [.add 17 2, .shift 16, .add 17 2, .shift 18, .add 68 4],
    [.add 17 2, .shift 16, .add 17 2, .shift 16, .add 17 2, .shift 10],
    [.shift 4, .add 1 2, .shift 19, .add 8 2],
    [.add 273 4, .shift 16, .add 273 4, .shift 16, .add 273 4, .shift 7],
    [.add 273 4, .shift 12, .add 273 4, .shift 12, .add 273 4, .shift 12, .add 273 4],
    [.add 1911 4, .shift 12, .add 1911 4, .shift 12, .add 1911 4, .shift 12, .add 1911 4],
    [.add (-1911#64) 4, .shift 12, .add (-1911#64) 4, .shift 12, .add (-1911#64) 4, .shift 12, .add (-1912#64) 4],
    [.add 819 4, .shift 12, .add 819 4, .shift 12, .add 819 4, .shift 12, .add 819 4],
    [.add (-819#64) 4, .shift 12, .add (-819#64) 4, .shift 12, .add (-819#64) 4, .shift 12, .add (-820#64) 4]
  ]).get i

private def maskStep (dst : Reg) : MaskStep → Op
  | .add value width => .core (Crypto.Poly1305.RISCV64.scalar (.addi dst dst value) width)
  | .shift amount => .core (Crypto.Poly1305.RISCV64.scalar (.slli dst dst amount) 2)

def mixMaskGroup (i : Fin 11) : List Op :=
  let dst := mixMaskRegister i
  .core (.core (.core (.lui dst ((BitVec.ofNat 32 (4096 * mixMaskUpper i)).signExtend 64)))) ::
    (mixMaskSteps i).map (maskStep dst)

def mixMaskStart (i : Fin 11) : Nat := (#v[7, 13, 19, 25, 32, 37, 44, 52, 60, 68, 76]).get i

def mixMasksCode : List Op := (List.finRange 11).flatMap mixMaskGroup

def mixClearIndex : Op := .core (Crypto.Poly1305.RISCV64.scalar (.addi 5 0 0) 2)

set_option maxRecDepth 8192 in
theorem mix_masks_bound (i : Fin 11) :
    (((mixInstructions.drop 1).drop (mixMaskStart i)).take (mixMaskGroup i).length).mapM decodeChunk = some (mixMaskGroup i) := by
  fin_cases i <;> decide +kernel

theorem mix_masks_setup_bound :
    byteLength ((mixInstructions.drop 1).take 7) = 14 ∧
    (((mixInstructions.drop 1).drop 7).take 78).mapM decodeChunk = some (mixMasksCode ++ [mixClearIndex]) := by
  decide +kernel

private theorem same_put (s : CPU) (r : Reg) (first last : BitVec 64) : (s.put r first).put r last = s.put r last := by
  simp [Crypto.RISCV64.CPU.put, Vector.set_set]

private theorem advance_put (s : CPU) (r : Reg) (value : BitVec 64) (n : Nat) :
    (s.put r value).advance n = (s.advance n).put r value := rfl

private theorem advance_twice (s : CPU) (n m : Nat) : (s.advance n).advance m = s.advance (n + m) := by
  simp [Crypto.RISCV64.CPU.advance, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem mix_mask_group_effect (s : CPU) (i : Fin 11) :
    runDecoded (mixMaskGroup i) s =
      (s.advance (((mixMaskGroup i).map Op.width).sum)).put (mixMaskRegister i) (mixMaskValue i) := by
  fin_cases i <;>
    simp (config := {decide := true}) [mixMaskGroup, mixMaskUpper, mixMaskSteps, mixMaskRegister, mixMaskValue, maskStep, Vector.get,
      runDecoded, Op.step, Op.width, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.width,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Instruction.step,
      same_put, advance_put, advance_twice]

private def mixMaskWidth (i : Fin 11) : Nat := (#v[20, 14, 16, 16, 12, 22, 26, 26, 26, 26, 26]).get i

private theorem mix_mask_width (i : Fin 11) : ((mixMaskGroup i).map Op.width).sum = mixMaskWidth i := by
  fin_cases i <;> decide +kernel

private def putMixMask (s : CPU) (i : Fin 11) : CPU :=
  (s.advance (mixMaskWidth i)).put (mixMaskRegister i) (mixMaskValue i)

private theorem mix_masks_fold (s : CPU) (groups : List (Fin 11)) :
    runDecoded (groups.flatMap mixMaskGroup) s = groups.foldl putMixMask s := by
  induction groups generalizing s with
  | nil => rfl
  | cons first tail ih =>
    simp only [List.flatMap_cons, run_append, mix_mask_group_effect, mix_mask_width, List.foldl_cons, putMixMask, ih]

structure MixMasks (s : CPU) : Prop where
  values : ∀ i : Fin 11, s.reg (mixMaskRegister i) = mixMaskValue i

def runMixMaskSetup (s : CPU) : CPU := runDecoded (mixMasksCode ++ [mixClearIndex]) s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem mix_mask_setup_effect (s : CPU) :
    let out := runMixMaskSetup s
    MixMasks out ∧ out.mem = s.mem ∧ out.pc = s.pc + 232#64 ∧ out.reg 5#5 = 0#64 ∧
    out.reg 10#5 = s.reg 10#5 ∧ out.reg 11#5 = s.reg 11#5 ∧ out.reg 12#5 = s.reg 12#5 ∧
    out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  have groups : List.finRange 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide +kernel
  unfold runMixMaskSetup mixMasksCode
  rw [run_append, mix_masks_fold, groups]
  let loaded := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).foldl putMixMask s
  have clear : runDecoded [mixClearIndex] loaded = (loaded.advance 2).put 5#5 0#64 := rfl
  rw [clear]
  constructor
  · constructor
    intro i
    fin_cases i <;>
      simp (config := {decide := true}) [loaded, putMixMask, mixMaskRegister, mixMaskWidth, mixMaskValue, Vector.get]
  · simp (config := {decide := true}) [loaded, putMixMask, mixMaskRegister, mixMaskWidth, Vector.get,
      advance_put, advance_twice]

end Crypto.AES128CTR.RISCV64
