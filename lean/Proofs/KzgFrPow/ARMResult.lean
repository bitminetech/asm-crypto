import Proofs.KzgFrPow.ARMRestoration
import Proofs.KzgFrInverse.PowBits

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_outside)
open Crypto.Kzg.FrInverse (oneWords decodeValue encodeValue radix encode_one encode_decodeValue
  encoded_canonical fold_power updatePower bitsFromHigh)
open Crypto.Kzg.FrInverse.ARM64 (written_limbs)
open Crypto.Kzg.FrSub (modulus)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open EthLib.Base.ByteOrder (toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)

def powerResult (s : State) : State := finishedPower (bodyEnd s)
def inputValue (s : State) : Nat := (readLimbs s.mem (baseRegion s).base).value
def resultValue (s out : State) : Nat := (readLimbs out.mem (resultRegion s).base).value

structure Execution (base : Word) (s out : State) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events out
  pc : out.pc = s.readReg64 .lr
  sp : out.sp = s.sp
  running : out.status = .Running
  success : out.readReg64 .x0 = 0#64
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  permissions : ∀ p, out.mem.perm p = s.mem.perm p
  frame : ∀ p, ¬(scratchRegion s).Contains p → ¬(resultRegion s).Contains p → out.mem.cells p = s.mem.cells p
  raw : resultValue s out = encodeValue (Fr.powNat (decodeValue (inputValue s)) (exponentAt s).value)
  canonical : resultValue s out < modulus
  decoded : FrInverse.decode (toLE 32 (resultValue s out)) =
    Fr.powNat (FrInverse.decode (toLE 32 (inputValue s))) (exponentAt s).value

private theorem final_value (s : State) (canonical : inputValue s < modulus) :
    (bitsFromHigh (exponentAt s).value (significant s)).foldl (updatePower (inputValue s)) oneWords.value =
      encodeValue (Fr.powNat (decodeValue (inputValue s)) (exponentAt s).value) := by
  let input := inputValue s
  let exponent := (exponentAt s).value
  have raw := encode_decodeValue input canonical
  have start : oneWords.value = encodeValue (Fr.powNat (decodeValue input) 0) := by
    rw [Fr.powNat_zero, encode_one]
    decide +kernel
  have folded := fold_power (decodeValue input) (bitsFromHigh exponent (rounds exponent 256)) 0
  have fits : exponent < 2 ^ 256 := limbs_fit _
  rw [raw, ← start, scanned_bits exponent fits] at folded
  exact folded

private theorem result_decoded {input output exponent : Nat} (canonical : input < modulus)
    (raw : output = encodeValue (Fr.powNat (decodeValue input) exponent)) :
    FrInverse.decode (toLE 32 output) = Fr.powNat (FrInverse.decode (toLE 32 input)) exponent := by
  unfold FrInverse.decode
  rw [ofLE_toLE, ofLE_toLE, Nat.mod_eq_of_lt (canonical.trans (by decide +kernel))]
  have fits : output < 256 ^ 32 := raw.symm ▸ (encoded_canonical _).trans (by decide +kernel)
  rw [Nat.mod_eq_of_lt fits, raw]
  exact FrInverse.decode_encodeValue _

private theorem negative_delta {base : Word} (c : Invocation base) (p : Word)
    (outside : ¬(scratchRegion c.cpu).Contains p) (off len : Nat) (fits : off + len ≤ 192) :
    len ≤ (p - (regionSlice (scratchRegion c.cpu) off len).base).toNat :=
  caller_outside_delta _ (c.sliceValid off len fits) _ (fun hit => outside (c.sliceInside _ _ fits _ hit))

private theorem initial_frame {base : Word} (c : Invocation base) (p : Word)
    (outside : ¬(scratchRegion c.cpu).Contains p) : (initialized c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have save := negative_delta c p outside 96 96 (by decide)
  change 96 ≤ (p - (saveRegion c.cpu).base).toNat at save
  rw [save_address] at save
  rw [c.initialMemory, writeLimbs, writeWords_outside _ _ _ _ _ (negative_delta c p outside 0 32 (by decide)),
    writeLimbs, writeWords_outside _ _ _ _ _ (negative_delta c p outside 32 32 (by decide)),
    frameMem, writeWords_outside _ _ _ _ _ save]

theorem Invocation.execute {base : Word} (c : Invocation base) : Execution base c.cpu (powerResult c.cpu) := by
  obtain ⟨body⟩ := c.body
  obtain ⟨⟨ev₁, before⟩, mem, stack, pc, live, success, saved⟩ :=
    finish_path_effect body.state body.pc body.outputGrant body.restoration
  obtain ⟨ev₀, head⟩ := body.path
  have path := head.append before
  have value : resultValue c.cpu (powerResult c.cpu) = acc (bodyEnd c.cpu) := by
    unfold resultValue powerResult acc
    rw [mem, body.dest]
    change (readLimbs (writeLimbs _ _ _) (c.cpu.readReg64 .x2)).value = _
    rw [written_limbs]
    simp only [slot, activeScratch, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have raw := value.trans (body.value.trans (final_value c.cpu c.canonical))
  refine ⟨⟨ev₀ ++ ev₁, path⟩, pc, stack, live, success, saved, path.keeps_permissions, ?_, raw,
    raw.symm ▸ encoded_canonical _, result_decoded c.canonical raw⟩
  intro p outsideStack outsideResult
  obtain ⟨scan⟩ := c.scanResult
  have locals : activeScratch (scanned c.cpu) = regionSlice (scratchRegion c.cpu) 0 96 := by
    change (⟨(scanned c.cpu).sp, 96⟩ : Region) = ⟨powerLocals c.cpu + 0#64, 96⟩
    rw [scan.stack, BitVec.add_zero]
  have away : ¬(activeScratch (scanned c.cpu)).Contains p := by
    rw [locals]
    exact fun hit => outsideStack (c.sliceInside 0 96 (by decide) _ hit)
  have noOutput := caller_outside_delta _ c.resultValid _ outsideResult
  unfold powerResult
  rw [mem, body.dest, writeLimbs, writeWords_outside _ _ _ _ _ noOutput, body.frame _ away]
  exact initial_frame c p outsideStack

end Crypto.Kzg.FrPow.ARM64
