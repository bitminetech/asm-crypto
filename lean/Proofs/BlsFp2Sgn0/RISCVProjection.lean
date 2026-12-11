import Proofs.BlsFpCanonical.RISCVStandardEqual
import Proofs.BlsFp2Sgn0.RISCVCode
import Proofs.BlsFpCanonical.RISCVSchedule
import Proofs.AES128CTR.RISCV64SailLinked
import Proofs.RISCV64.Generated.SailBlsFp2Sgn0Decode

namespace Crypto.BlsFp2Sgn0.RISCV64

open LeanRV64D (instruction)
open Crypto.RISCV64 (Addr Access CPU MemorySchedule)
open Crypto.RISCV64.SailPort

abbrev PolyOp := Crypto.Poly1305.RISCV64.Op
abbrev ExtendedOp := Crypto.AES128CTR.RISCV64.Op

theorem extend_legacy (code : Array UInt8) {op : PolyOp} (decoded : Crypto.Poly1305.RISCV64.decodeChunk code = some op) :
    Crypto.AES128CTR.RISCV64.decodeChunk code = some (.core op) := by
  simp [Crypto.AES128CTR.RISCV64.decodeChunk, decoded]

theorem core_projection {width : Nat} {ast : instruction} {op : PolyOp}
    (extended : aesInstruction (width, ast) = some (.core op)) : polyInstruction (width, ast) = some op := by
  unfold aesInstruction at extended
  split at extended <;> try cases extended
  obtain ⟨projected, projection, equal⟩ := Option.bind_eq_some_iff.mp extended
  cases equal
  exact projection

private theorem extended_projection {width : Nat} {ast : instruction} {op : PolyOp}
    (original : polyInstruction (width, ast) = some op) : aesInstruction (width, ast) = some (.core op) := by
  unfold aesInstruction
  split
  · rename_i _ _ _ _ same
    change ast = _ at same
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, shaInstruction, expanded, scalarOp, Crypto.RISCV64.SailPort.scalar] at original
  · rename_i _ _ _ same
    change ast = _ at same
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, shaInstruction, expanded, scalarOp, Crypto.RISCV64.SailPort.scalar] at original
  · rename_i _ _ _ _ same
    change ast = _ at same
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, shaInstruction, expanded, scalarOp, Crypto.RISCV64.SailPort.scalar] at original
  · rename_i _ _ _ same
    change ast = _ at same
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, shaInstruction, expanded, scalarOp, Crypto.RISCV64.SailPort.scalar] at original
  · rw [original]
    rfl

abbrev SailRun {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule aesInstruction Crypto.AES128CTR.RISCV64.Op.width Crypto.AES128CTR.RISCV64.Op.step Crypto.AES128CTR.RISCV64.Op.accesses env

theorem extend_schedule {P : Addr → Prop} {env : MemorySchedule P} {t : Nat}
    {m final : Machine} {s out : CPU} {events : List (List Access)}
    (run : OpSchedule polyInstruction Crypto.Poly1305.RISCV64.Op.width Crypto.Poly1305.RISCV64.Op.step Crypto.Poly1305.RISCV64.Op.accesses env t m s events final out) :
    SailRun env t m s events final out := by
  induction run with
  | nil tick m s => exact .nil tick m s
  | @cons t m next final s out op ast events fetched projection retired _ ih =>
    exact OpSchedule.cons (op := Crypto.AES128CTR.RISCV64.Op.core op) fetched (extended_projection projection) retired ih

theorem wrapper_certificate (m : Machine) (profile : DecodeProfile m) {i : Nat}
    (inside : i < riscvInstructions.length) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk riscvInstructions m i := by
  apply blsfp2sgn0DecodeAtStarts m profile
  rw [← Option.some.inj blsfp2sgn0DecodeStartsComplete]
  exact List.mem_range.mpr inside

theorem project_wrapper_chunk (m : Machine) (profile : DecodeProfile m) {i : Nat}
    (inside : i < riscvInstructions.length) {op : PolyOp}
    (legacy : Crypto.Poly1305.RISCV64.decodeChunk riscvInstructions[i]! = some op) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk riscvInstructions m i := by
  obtain ⟨width, ast, extended, decoded, view, result⟩ := wrapper_certificate m profile inside
  have eq := Option.some.inj (result.symm.trans (extend_legacy _ legacy))
  subst extended
  exact ⟨width, ast, op, decoded, core_projection view, legacy⟩

end Crypto.BlsFp2Sgn0.RISCV64
