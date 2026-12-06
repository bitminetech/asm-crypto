import Proofs.AES128GCMAE.OtherCode
import Proofs.AES128CTR.RISCV64SailLinked
import Proofs.RISCV64.Generated.SailAES128GCMAEDecode

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op decodeChunk validAES)
open Crypto.Keccak256 (CodeLoaded DecodedBytes)
open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 18000

private theorem fetch_mem (op : Op) (s : CPU) : Access.fetch s.pc op.width ∈ op.accesses s := by
  cases op with
  | core inner => exact Crypto.Poly1305.RISCV64.sail_head_fetch inner s
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => simp [Op.accesses, Op.width]

private theorem aesOperands_retire {m : Machine} {s : CPU} {ast : instruction} {op : Op}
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

private theorem operands_checked : (instructions.all fun chunk => (decodeChunk chunk).any validAES) = true := by
  decide +kernel

private theorem decoder_certificate (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < instructions.length) : ChunkImageDecodeAt aesInstruction decodeChunk instructions m i := by
  apply aes128gcmaeDecodeAtStarts m profile
  rw [← Option.some.inj aes128gcmaeDecodeStartsComplete]
  exact List.mem_range.mpr inside

set_option maxHeartbeats 8000000 in
theorem fetched_retires_from_certificate {chunks : List (Array UInt8)}
    {s : CPU} {m : Machine} {base : Addr} {off : Nat} {op : Op}
    (site : DecodedBytes decodeChunk Op.width chunks 0 off op)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base chunks)
    (placement : ChunkCodePlacement chunks base s.mem)
    (memory : OperandMemory s (op.accesses s)) (board : ScalarBoard m) (view : StateAgrees m s)
    (certified : ∀ i, i < chunks.length → ChunkImageDecodeAt aesInstruction decodeChunk chunks m i)
    (checked : (chunks.all fun chunk => (decodeChunk chunk).any validAES) = true) :
    ∃ ast next, decodeFetched m (instructionBits s.mem s.pc) = some (op.width, .ok ast m) ∧
      aesInstruction (op.width, ast) = some op ∧ stepScalar.run m = .ok (some ast) next ∧
      StateAgrees next (op.step s) ∧ SystemRegistersAgree m next := by
  have permitted := List.all_eq_true.mp memory.permitted _ (fetch_mem op s)
  have even := beq_iff_eq.mp (Bool.and_eq_true_iff.mp permitted).1
  obtain ⟨packed, fetchPlace⟩ := placement.site_fetch site pc even
  obtain ⟨ast, decode, projected⟩ := certified_packed_chunk_fetched site code pc packed
    (certified site.before.length (DecodedBytes.live_chunk site code).1)
  have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have valid : validAES op = true := by
    simpa [site.decoded] using List.all_eq_true.mp checked site.bytes member
  obtain ⟨next, retired, related, unchanged⟩ := aesOperands_retire board view even valid memory projected
  exact ⟨ast, next, decode, projected,
    stepScalar_of_fetch (board.fetch view.regs.pc view.ram fetchPlace) decode board.compressed retired, related, unchanged⟩

theorem fetched_retires {s : CPU} {m : Machine} {base : Addr} {off : Nat} {op : Op}
    (site : DecodedBytes decodeChunk Op.width instructions 0 off op)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base instructions)
    (placement : ChunkCodePlacement instructions base s.mem)
    (memory : OperandMemory s (op.accesses s)) (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ ast next, decodeFetched m (instructionBits s.mem s.pc) = some (op.width, .ok ast m) ∧
      aesInstruction (op.width, ast) = some op ∧ stepScalar.run m = .ok (some ast) next ∧
      StateAgrees next (op.step s) ∧ SystemRegistersAgree m next :=
  fetched_retires_from_certificate site pc code placement memory board view
    (fun i inside => decoder_certificate m i board.decode inside) operands_checked

end Crypto.AES128GCMAE.RISCV64
