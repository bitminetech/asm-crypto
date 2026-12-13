import Proofs.KzgShiftVals.ARMLinked

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.Kzg.FrMul.ARM64 (Operands stack_preserved serial_effect)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs wordAt writeLimbs)
open Crypto.Baseline (Region)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

def product (s : State) : State := runDecoded Crypto.Kzg.FrMul.ARM64.code s

structure Product (s t : State) : Prop where
  value : (readLimbs t.mem (s.readReg64 .x2)).value =
    FrMul.referenceValue (readLimbs s.mem (s.readReg64 .x0)).value (readLimbs s.mem (s.readReg64 .x1)).value
  writes : ∃ result : Words, t.mem = writeLimbs s.mem (s.readReg64 .x2) result
  returns : t.pc = s.readReg64 .lr
  live : t.status = s.status
  stack : t.sp = s.sp
  saved : RegisterFrame nativeSaved s t

theorem read_written (m : Memory) (p : Word) (w : Words) :
    readLimbs (writeLimbs m p w) p = w := by
  have limb (i : Fin 4) :=
    Crypto.HMACSHA256.ARM64.writeWords_word m p (wordAt w) 4 i.val i.isLt (by decide)
  cases w
  simp [readLimbs, writeLimbs, wordAt] at limb ⊢
  exact ⟨by simpa using limb 0, limb 1, limb 2, limb 3⟩

private theorem byte_value (w : Words) : ofLE (toLE 32 w.value) = w.value := by
  rw [ofLE_toLE, Nat.mod_eq_of_lt (show w.value < 256 ^ 32 from w.value_lt)]

theorem product_effect (s : State) (grants : Operands s) : Product s (product s) := by
  obtain ⟨words, memory, math, site, status, _⟩ := serial_effect s grants
  have reduced : FrMul.referenceValue (readLimbs s.mem (s.readReg64 .x0)).value
      (readLimbs s.mem (s.readReg64 .x1)).value < 256 ^ 32 :=
    (Nat.mod_lt _ (by decide : 0 < FrSub.modulus)).trans (by decide +kernel : FrSub.modulus < 256 ^ 32)
  have numeric := congrArg ofLE math
  rw [FrMul.referenceBytes, byte_value words, byte_value (readLimbs s.mem (s.readReg64 .x0)),
    byte_value (readLimbs s.mem (s.readReg64 .x1)), ofLE_toLE, Nat.mod_eq_of_lt reduced] at numeric
  have output : readLimbs (product s).mem (s.readReg64 .x2) = words := by
    rw [show (product s).mem = _ from memory]
    exact read_written _ _ _
  refine ⟨(congrArg Words.value output).trans numeric, ⟨words, memory⟩, site, status, stack_preserved s, ?_⟩
  apply decoded_register_frame
  decide +kernel

theorem Product.outside {s t : State} (r : Product s t)
    (extent : (⟨s.readReg64 .x2, 32⟩ : Region).Valid) (p : Word)
    (outside : ¬(⟨s.readReg64 .x2, 32⟩ : Region).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  obtain ⟨words, memory⟩ := r.writes
  rw [memory, writeLimbs]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (caller_outside_delta _ extent _ outside)

theorem product_replay {base : Word} {s : State} (site : s.pc = multiplyBase base)
    (loaded : (imageAt base .multiply).CodeLoaded s.mem) (active : s.status = .Running)
    (grants : Operands s) :
    ∃ trace, Replay (imageAt base .multiply) s Crypto.Kzg.FrMul.ARM64.code trace (product s) ∧
      LinkedExecution (imageAt base) s trace (product s) ∧ Product s (product s) := by
  have effect := product_effect s grants
  have zero : s.pc = multiplyBase base + BitVec.ofNat 64 0 := by simpa using site
  have checked := Crypto.Kzg.FrMul.ARM64.verified_code.2
  obtain ⟨trace, path⟩ := fragment_replay checked zero loaded (effect.live.trans active)
  exact ⟨trace, path, replay_linked (routine := Image.multiply) path (checkStraightLine_permitted checked), effect⟩

end Crypto.Kzg.ShiftVals.ARM64
