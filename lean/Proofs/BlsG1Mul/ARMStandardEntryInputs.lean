import Proofs.BlsG1Mul.ARMStandardEntryMemory
import Proofs.BlsG1Add.ARMStandardSelectorComplete

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Double (pointValue coordinates readPoint decode)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open EthLib.Cryptography.Bls (Fp G1)

theorem capture_outside {base : Word} {s : State} (mem : EntryMemory base s)
    (cap : Capture s (captured s)) (a : Word) (away : ¬(outerStack s).Contains a) :
    (captured s).mem.cells a = s.mem.cells a := by
  rw [cap.memory]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (saved_valid s mem.stackValid) a
    (fun h => away (saved_inside s mem.stackValid a h)))

theorem capture_input {base : Word} {s : State} (mem : EntryMemory base s)
    (cap : Capture s (captured s)) {p : G1 Fp} (point : pointValue s.mem (s.readReg64 .x0) = coordinates p) :
    pointValue (captured s).mem ((captured s).readReg64 .x20) = coordinates p := by
  rw [cap.point]
  apply Eq.trans (b := pointValue s.mem (s.readReg64 .x0)) _ point
  apply Crypto.BlsG1Add.Standard.ARM64.point_agrees _ _ _ mem.pointValid
  intro a hit
  exact capture_outside mem cap a (fun inside => mem.pointAway a ⟨inside,hit⟩)

theorem capture_scalar {base : Word} {s : State} (mem : EntryMemory base s)
    (cap : Capture s (captured s)) :
    readLimbs (captured s).mem ((captured s).readReg64 .x22) = readLimbs s.mem (s.readReg64 .x1) := by
  rw [cap.scalar]
  have word (offset : Nat) (bound : offset+8 ≤ 32) :
      (captured s).mem.read64 (s.readReg64 .x1+BitVec.ofNat 64 offset) =
        s.mem.read64 (s.readReg64 .x1+BitVec.ofNat 64 offset) := by
    apply read64_eq_of_cells; intro i
    apply capture_outside mem cap
    intro stack; apply mem.scalarAway _ ⟨stack,?_⟩
    change (entryScalar s).Contains ((entryScalar s).base+BitVec.ofNat 64 offset+BitVec.ofNat 64 i.val)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ mem.scalarValid _ (by change offset+(i.val : Nat) < 32; have := i.isLt; omega)
  have w0 := word 0 (by decide)
  simp only [BitVec.add_zero] at w0
  have w1 := word 8 (by decide)
  have w2 := word 16 (by decide)
  have w3 := word 24 (by decide)
  simpa only [readLimbs,BitVec.add_zero,w0,w1,w2,w3]

#print axioms capture_input
#print axioms capture_scalar
end Crypto.BlsG1Mul.ARM64.Standard
