import Proofs.KzgRootsOfUnity.ARMCode

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State Instr Program)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation PureOperation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrInverse.ARM64 (declared_instruction)
open Crypto.Poly1305.ARM64 (decodeAt localInstruction)

def powerAnchor (base : Word) : Word :=
  powerBase base - BitVec.ofInt 64 Crypto.Kzg.FrInverse.arm64PowerDelta

inductive Code where
  | roots | fromU64 | inverse | power | multiply

def imageAt (base : Word) : Code → Program
  | .roots => image base
  | .fromU64 => Crypto.Kzg.FrFromU64.ARM64.codeImage (fromU64Base base)
  | .inverse => Crypto.Kzg.FrInverse.ARM64.inverseImage (powerAnchor base)
  | .power => Crypto.Kzg.FrInverse.ARM64.powerImage (powerBase base)
  | .multiply => Crypto.Kzg.FrMul.ARM64.program (multiplyBase base)

private theorem lift_execution {A B : Type} {sourceImage : A → Program} {into : B → Program}
    (select : ∀ a : A, ∃ b : B, sourceImage a = into b) {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution sourceImage s events t) : LinkedExecution into s events t := by
  induction path with
  | nil _ live => exact .nil _ live
  | @step before after op tag tail permitted running declared fetched _ path =>
    obtain ⟨replacement, matchImage⟩ := select tag
    exact LinkedExecution.step (routine := replacement) permitted running (matchImage ▸ declared)
      (matchImage ▸ fetched) path

theorem exact_power {base : Word} :
    Crypto.Kzg.FrInverse.ARM64.powerBase (powerAnchor base) = powerBase base :=
  BitVec.sub_add_cancel _ _

theorem power_anchor_multiply {base : Word} :
    Crypto.Kzg.FrInverse.ARM64.productBase (powerAnchor base) = multiplyBase base := by
  rw [Crypto.Kzg.FrInverse.ARM64.productBase, exact_power, powerBase, multiplyBase, BitVec.add_assoc]
  rfl

theorem call_from_u64_multiply {base : Word} :
    Crypto.Kzg.FrFromU64.ARM64.multiplyBase (fromU64Base base) = multiplyBase base := by
  rw [Crypto.Kzg.FrFromU64.ARM64.multiplyBase, fromU64Base, multiplyBase, BitVec.add_assoc]
  rfl

theorem lift_from_u64 {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (Crypto.Kzg.FrFromU64.ARM64.imageAt (fromU64Base base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  apply lift_execution _ run
  intro tag
  cases tag
  · exact ⟨.fromU64, rfl⟩
  · refine ⟨.multiply, ?_⟩
    change Crypto.Kzg.FrMul.ARM64.program (Crypto.Kzg.FrFromU64.ARM64.multiplyBase (fromU64Base base)) = _
    rw [call_from_u64_multiply]
    rfl

theorem lift_power {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (Crypto.Kzg.FrInverse.ARM64.imageAt (powerAnchor base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  apply lift_execution _ run
  intro tag
  cases tag
  · exact ⟨.inverse, rfl⟩
  · refine ⟨.power, ?_⟩
    change Crypto.Kzg.FrInverse.ARM64.powerImage (Crypto.Kzg.FrInverse.ARM64.powerBase (powerAnchor base)) = _
    rw [exact_power]
    rfl
  · refine ⟨.multiply, ?_⟩
    change Crypto.Kzg.FrMul.ARM64.program (Crypto.Kzg.FrInverse.ARM64.productBase (powerAnchor base)) = _
    rw [power_anchor_multiply]
    rfl

theorem wrapper_step {base : Word} {s : State} {offset : Nat} {op : Instr} (placed : s.pc = base + BitVec.ofNat 64 offset)
    (fits : offset < 2 ^ 64) (decoded : decodeAt image offset = some op)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (running : s.status = .Running)
    (operation : Operation op) (retires : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have relative : (s.pc - base).toNat = offset := by
    rw [placed, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declaration := declared_instruction arm64Instructions base s.pc offset op relative decoded
  exact .step (routine := Code.roots) operation running declaration (loaded_fetch_of_fetch loaded declaration)
    (.nil _ retires)

end Crypto.Kzg.RootsOfUnity.ARM64
