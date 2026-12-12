import Proofs.KzgRootsOfUnity.Qualified.ARMLoopControl
import Proofs.KzgFrMul.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.Baseline (Region)
open Crypto.Kzg.FrInverse (encodeValue encode_mul)
open Crypto.Kzg.FrMul.ARM64 (Operands stack_preserved serial_effect)
open Crypto.Kzg.FrSub (modulus)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)

def multiply (s : State) := runDecoded Crypto.Kzg.FrMul.ARM64.code s

structure ProductFacts (entry out : State) (a b : Fr) : Prop where
  value : (readLimbs out.mem (entry.readReg64 .x2)).value = encodeValue (a * b)
  result : ∃ words : Words, out.mem = writeLimbs entry.mem (entry.readReg64 .x2) words
  returnPC : out.pc = entry.readReg64 .lr
  status : out.status = entry.status
  stack : out.sp = entry.sp
  abi : RegisterFrame nativeSaved entry out

theorem limbs_written (m : Arm64.Memory) (address : Word) (output : Words) :
    readLimbs (writeLimbs m address output) address = output := by
  have limb (i : Fin 4) :=
    Crypto.HMACSHA256.ARM64.writeWords_word m address (wordAt output) 4 i.val i.isLt (by decide)
  cases output
  simp [readLimbs, writeLimbs, wordAt] at limb ⊢
  exact ⟨by simpa using limb 0, limb 1, limb 2, limb 3⟩

set_option maxRecDepth 8192 in
theorem product_effect (s : State) (a b : Fr) (args : Operands s)
    (left : (readLimbs s.mem (s.readReg64 .x0)).value = encodeValue a)
    (right : (readLimbs s.mem (s.readReg64 .x1)).value = encodeValue b) :
    ProductFacts s (multiply s) a b := by
  obtain ⟨words, wrote, result, pc, active, _⟩ := serial_effect s args
  have value (w : Words) : ofLE (toLE 32 w.value) = w.value := by
    rw [ofLE_toLE, Nat.mod_eq_of_lt (show w.value < 256 ^ 32 from w.value_lt)]
  have expected : encodeValue (a * b) < 256 ^ 32 :=
    (Crypto.Kzg.FrInverse.encoded_canonical (a * b)).trans (by decide +kernel : modulus < 256 ^ 32)
  have resultValue := congrArg ofLE result
  rw [Crypto.Kzg.FrMul.referenceBytes, value words, value (readLimbs s.mem (s.readReg64 .x0)),
    value (readLimbs s.mem (s.readReg64 .x1)), left, right, encode_mul, ofLE_toLE, Nat.mod_eq_of_lt expected] at resultValue
  have output : readLimbs (multiply s).mem (s.readReg64 .x2) = words := by
    rw [show (multiply s).mem = _ from wrote]
    exact limbs_written _ _ _
  refine ⟨(congrArg Words.value output).trans resultValue, ⟨words, wrote⟩, pc, active, stack_preserved s, ?_⟩
  apply decoded_register_frame
  decide +kernel

theorem product_replay {base : Word} {s : State} (pc : s.pc = multiplyBase base)
    (loaded : (imageAt base .multiply).CodeLoaded s.mem) (running : s.status = .Running)
    {a b : Fr} (facts : ProductFacts s (multiply s) a b) :
    ∃ events, Crypto.Poly1305.ARM64.Replay (imageAt base .multiply) s
      Crypto.Kzg.FrMul.ARM64.code events (multiply s) := by
  have pos : s.pc = multiplyBase base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨events, path⟩ := fragment_replay Crypto.Kzg.FrMul.ARM64.verified_code.2 pos loaded
    (facts.status.trans running)
  exact ⟨events, path⟩

theorem ProductFacts.outside {s t : State} {a b : Fr} (run : ProductFacts s t a b)
    (output : (⟨s.readReg64 .x2, 32⟩ : Region).Valid) (address : Word)
    (outside : ¬(⟨s.readReg64 .x2, 32⟩ : Region).Contains address) :
    t.mem.cells address = s.mem.cells address := by
  obtain ⟨words, memory⟩ := run.result
  rw [memory, writeLimbs]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (caller_outside_delta _ output _ outside)

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
