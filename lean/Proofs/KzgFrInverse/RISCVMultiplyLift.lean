import Proofs.KzgFrInverse.RISCVLinked

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Keccak256 (instructionAt decodedBytes DecodedBytes)

abbrev liftProduct (op : Crypto.Poly1305.RISCV64.Op) : Op := .core (.core op)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem decoded_product :
    decoded Routine.multiply.bytes =
      (Crypto.Poly1305.RISCV64.decoded Routine.multiply.bytes).map
        (List.map (fun (entry : Nat × Crypto.Poly1305.RISCV64.Op) => (entry.1, liftProduct entry.2))) := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem multiply_decode {off : Nat} {op : Crypto.Poly1305.RISCV64.Op}
    (parsed : Crypto.Poly1305.RISCV64.decodeAt Routine.multiply.bytes off = some op) :
    Routine.multiply.decode off = some (liftProduct op) := by
  unfold Crypto.Poly1305.RISCV64.decodeAt instructionAt at parsed
  obtain ⟨ops, scanned, selected⟩ := Option.bind_eq_some_iff.mp parsed
  unfold Routine.decode instructionAt
  change (decoded Routine.multiply.bytes).bind _ = _
  rw [decoded_product, scanned]
  change ((ops.map (fun item => (item.1, liftProduct item.2))).find? (fun entry => entry.1 == off)).bind _ = _
  obtain ⟨item, found, result⟩ := Option.bind_eq_some_iff.mp selected
  have passed : (ops.map (fun item => (item.1, liftProduct item.2))).find? (fun entry => entry.1 == off) =
      some (item.1, liftProduct item.2) := by
    rw [List.find?_map]
    exact congrArg (Option.map (fun item : Nat × Crypto.Poly1305.RISCV64.Op => (item.1, liftProduct item.2))) found
  rw [passed]
  exact congrArg (fun q => some (liftProduct q)) (Option.some.inj result)

set_option maxRecDepth 16384 in
theorem of_multiply {base : Addr} {s t : CPU} {events : List (List Access)}
    {ops : List Crypto.Poly1305.RISCV64.Op} (loaded : LinkedCodeLoaded base s.mem)
    (path : Crypto.Poly1305.RISCV64.Replay Routine.multiply.bytes (Routine.multiply.address base) s ops events t) :
    LinkedReplay base s events t := by
  induction path with
  | nil => exact .nil _
  | @step s out op ops events fetched grants _ ih =>
    let off := (s.pc - Routine.multiply.address base).toNat
    have pos : s.pc = Routine.multiply.address base + BitVec.ofNat 64 off :=
      (Crypto.ARM64.Imported.address_reconstruct _ _).symm
    have fits : off < 2 ^ 64 := (s.pc - Routine.multiply.address base).isLt
    have parsed : Crypto.Poly1305.RISCV64.decodeAt Routine.multiply.bytes off = some op := by
      cases h : Crypto.Poly1305.RISCV64.decodeAt Routine.multiply.bytes off with
      | none =>
        change (Crypto.Poly1305.RISCV64.decodeAt Routine.multiply.bytes off).bind _ = some op at fetched
        rw [h] at fetched
        cases fetched
      | some expected =>
        have fetchedPrior := Crypto.Poly1305.RISCV64.fetch_loaded (loaded.bytes .multiply) pos fits h
        exact fetchedPrior.symm.trans fetched
    have actual := Routine.fetch_loaded loaded pos fits (multiply_decode parsed)
    exact .step actual grants (ih (loaded.after_step (op := liftProduct op) grants))

end Crypto.Kzg.FrInverse.RISCV64
