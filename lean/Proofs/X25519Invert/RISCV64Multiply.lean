import Proofs.X25519Invert.RISCV64Linked

namespace Crypto.X25519.Invert.RISCV64

set_option maxRecDepth 8192

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Keccak256 (byteLength instructionAt decodeSequence)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Poly1305.RISCV64 (Replay loaded)

private def liftMul (op : Crypto.Poly1305.RISCV64.Op) : Op := .core (.core op)

private theorem decodeMulChunk {bytes : Array UInt8} {op : Crypto.Poly1305.RISCV64.Op}
    (different : bytes ≠ #[0x33, 0x53, 0x23, 0x01])
    (parsed : Crypto.Poly1305.RISCV64.decodeChunk bytes = some op) : decodeChunk bytes = some (liftMul op) := by
  unfold decodeChunk
  rw [if_neg different]
  unfold Crypto.AES128CTR.RISCV64.decodeChunk
  rw [parsed]
  rfl

private theorem scanMul {bytes : List (Array UInt8)} (limit atByte : Nat)
    (different : ∀ chunk ∈ bytes, chunk ≠ #[0x33, 0x53, 0x23, 0x01])
    {ops : List (Nat × Crypto.Poly1305.RISCV64.Op)}
    (scan : decodeSequence Crypto.Poly1305.RISCV64.decodeChunk Crypto.Poly1305.RISCV64.Op.width limit atByte bytes = some ops) :
    decodeSequence decodeChunk Op.width limit atByte bytes = some (ops.map (fun item => (item.1, liftMul item.2))) := by
  induction bytes generalizing atByte ops with
  | nil =>
    by_cases h : atByte = limit <;> simp [decodeSequence, h] at scan ⊢
    rw [← scan]
  | cons chunk rest ih =>
    simp only [decodeSequence] at scan ⊢
    obtain ⟨op, found, restScan⟩ := Option.bind_eq_some_iff.mp scan
    rw [decodeMulChunk (different chunk List.mem_cons_self) found]
    change (guard (0 < op.width ∧ op.width = chunk.size) >>= _) = some _
    obtain ⟨unit, checked, scan⟩ := Option.bind_eq_some_iff.mp restScan
    rw [checked]
    obtain ⟨opsTail, parsed, populated⟩ := Option.bind_eq_some_iff.mp scan
    have tail := ih (atByte + op.width) (fun x hx => different x (List.mem_cons_of_mem _ hx)) parsed
    change (decodeSequence decodeChunk Op.width limit (atByte + op.width) rest >>= _) = _
    rw [tail]
    rw [← Option.some.inj populated]
    rfl

private theorem multiply_decode {off : Nat} {op : Crypto.Poly1305.RISCV64.Op}
    (parsed : Crypto.Poly1305.RISCV64.decodeAt mulInstructions off = some op) :
    Routine.multiply.decode off = some (liftMul op) := by
  unfold Crypto.Poly1305.RISCV64.decodeAt Crypto.Poly1305.RISCV64.decoded instructionAt at parsed
  obtain ⟨ops, scanned, selected⟩ := Option.bind_eq_some_iff.mp parsed
  have all : (mulInstructions.all fun bytes => bytes != #[0x33, 0x53, 0x23, 0x01]) = true := by decide +kernel
  have different (chunk : Array UInt8) (h : chunk ∈ mulInstructions) : chunk ≠ #[0x33, 0x53, 0x23, 0x01] := by
    intro same
    have selected := List.all_eq_true.mp all _ h
    rw [same] at selected
    contradiction
  have decoded := scanMul _ _ different scanned
  unfold Routine.decode instructionAt
  change ((decodeSequence decodeChunk Op.width (byteLength mulInstructions) 0 mulInstructions).bind _) = _
  rw [decoded, Option.bind_some]
  obtain ⟨item, found, result⟩ := Option.bind_eq_some_iff.mp selected
  have passed : (ops.map (fun item => (item.1, liftMul item.2))).find? (fun entry => entry.1 == off) =
      some (item.1, liftMul item.2) := by
    rw [List.find?_map]
    exact congrArg (Option.map (fun item : Nat × Crypto.Poly1305.RISCV64.Op => (item.1, liftMul item.2))) found
  rw [passed]
  exact congrArg (fun q => some (liftMul q)) (Option.some.inj result)

theorem LinkedReplay.of_multiply {base : Addr} {s out : CPU}
    {ops : List Crypto.Poly1305.RISCV64.Op} {events : List (List Access)}
    (path : Replay mulInstructions (Routine.multiply.address base) s ops events out)
    (code : LinkedCodeLoaded base s.mem) : LinkedReplay base s events out := by
  induction path with
  | nil => exact .nil _
  | @step s out op ops events fetched grants _ ih =>
    let off := (s.pc - Routine.multiply.address base).toNat
    have pos : s.pc = Routine.multiply.address base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    have fits : off < 2 ^ 64 := (s.pc - Routine.multiply.address base).isLt
    have parsed : Crypto.Poly1305.RISCV64.decodeAt mulInstructions off = some op := by
      cases h : Crypto.Poly1305.RISCV64.decodeAt mulInstructions off with
      | none =>
        change (Crypto.Poly1305.RISCV64.decodeAt mulInstructions off).bind _ = some op at fetched
        rw [h] at fetched
        cases fetched
      | some expected =>
        have fetchedPrior := Crypto.Poly1305.RISCV64.fetch_loaded (code.bytes .multiply) pos fits h
        exact fetchedPrior.symm.trans fetched
    have actual := Routine.fetch_loaded code pos fits (multiply_decode parsed)
    exact .step actual grants (ih (code.after_step (op := liftMul op) grants))

end Crypto.X25519.Invert.RISCV64
