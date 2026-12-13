import Proofs.KzgValidateG1.RISCVLinkedHalfword
import Models.RISCV64SailDecodeAES
import Proofs.AES128CTR.RISCV64SailLinked
import Proofs.RISCV64.SailBorrowPlacement

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.KzgValidateG1.Image (riscvInstructions)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op validAES)
open Crypto.Keccak256 (DecodedBytes CodeLoaded byteLength instructionAt decodeSequence decodedBytes)
open LeanRV64D LeanRV64D.Functions

private theorem operands_retire {m : Machine} {s : CPU} {ast : instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (valid : validAES op = true) (mem : OperandMemory s (op.accesses s))
    (p : aesInstruction (op.width,ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  generalize width : op.width = bytes at p ⊢
  unfold aesInstruction at p
  simp only at p
  split at p
  next imm b d =>
    obtain rfl := Option.some.inj p
    cases b with | Regidx b =>
      cases d with | Regidx d =>
        subst bytes
        let a := s.reg b + imm.signExtend 64
        have occurs : Access.read a .word ∈ (Op.loadUnsignedWord d b (imm.signExtend 64)).accesses s := by
          simp [Op.accesses,a]
        obtain ⟨place,alignment⟩ := mem.data occurs rfl
        have read := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp mem.permitted _ occurs)).2
        have next := board.of_system (SystemRegistersAgree.setNextPC m (s.advance 4).pc)
        exact aes_lwu_retires m s view d b imm next.bare (next.data (w := .word) alignment)
          (next.physical place alignment (.inl rfl)) (next.ordinary place).1 read
  next r d =>
    obtain rfl := Option.some.inj p
    cases r; cases d; subst bytes
    exact aes_seqz_retires m s view _ _
  next imm r d =>
    obtain rfl := Option.some.inj p
    cases r; cases d; subst bytes
    exact aes_xori_retires m s view _ _ _
  next imm r =>
    obtain rfl := Option.some.inj p
    cases r; subst bytes
    exact aes_bgez_retires m s view _ _ _ board.misa (by decide) (evenAddress_add even (beq_iff_eq.mp valid))
  next =>
    cases eq : polyInstruction (bytes,ast) with
    | none => simp [eq] at p
    | some inner =>
      have same : Op.core inner = op := by simpa [eq] using p
      subst op
      subst bytes
      exact polyOperand_retire board view even valid mem eq

theorem baseline_site {offset : Nat} {op : Op} (atOffset :
    instructionAt (decodeSequence decodeChunk Operation.width (byteLength riscvInstructions)
      0 riscvInstructions) offset = some (.baseline op)) :
    Nonempty (DecodedBytes decodeChunk Operation.width riscvInstructions 0 offset (.baseline op)) := by
  unfold instructionAt at atOffset
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp atOffset
  obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp found
  have site : entry = (offset, .baseline op) :=
    Prod.ext (by simpa using List.find?_some selected) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some selected
  rw [site] at present
  exact decodedBytes scanned present

theorem baseline_projection (ast : LeanRV64D.instruction) (bytes : Nat) (op : Op)
    (h : sailOperation (bytes, ast) = some (.baseline op)) :
    aesInstruction (bytes, ast) = some op := by
  unfold sailOperation at h
  split at h
  · cases Option.some.inj h
  · cases eq : aesInstruction (bytes, ast) with
    | none => simp [eq] at h
    | some r => simpa [eq] using h

theorem linked_baseline {base : Addr} {offset : Nat} {s : CPU} {m : Machine} {op : Op}
    (site : DecodedBytes decodeChunk Operation.width riscvInstructions 0 offset (.baseline op))
    (board : ScalarBoard m) (view : StateAgrees m s)
    (pc : s.pc = base + BitVec.ofNat 64 offset) (even : s.pc.toNat % 2 = 0)
    (image : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) base riscvInstructions)
    (place : ChunkCodePlacement riscvInstructions base s.mem)
    (data : OperandMemory s (op.accesses s))
    (valid : validAES op = true) :
    ∃ ast out, sailOperation (op.width, ast) = some (.baseline op) ∧
      stepScalar.run m = .ok (some ast) out ∧ StateAgrees out (op.step s) ∧ SystemRegistersAgree m out := by
  obtain ⟨packed, fetch⟩ := place.site_fetch site pc even
  have index := (DecodedBytes.live_chunk site image).1
  have siteCert := kzgvalidateg1DecodeAtStarts m board.decode site.before.length
    (by rw [← Option.some.inj kzgvalidateg1DecodeStartsComplete]; exact List.mem_range.mpr index)
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site image pc packed siteCert
  have baseline := baseline_projection ast op.width op projected
  obtain ⟨out, retired, nextView, stable⟩ := operands_retire board view even valid data baseline
  exact ⟨ast, out, projected,
    stepScalar_of_fetch (board.fetch view.regs.pc view.ram fetch) decoded board.compressed retired, nextView, stable⟩

#print axioms linked_baseline

end Crypto.KzgValidateG1.RISCV64
