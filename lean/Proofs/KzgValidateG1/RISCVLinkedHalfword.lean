import Proofs.KzgValidateG1.RISCVHalfword
import Proofs.RISCV64.Generated.SailKzgValidateG1Decode
import Proofs.RISCV64.SailChunkRun

set_option maxRecDepth 13000
set_option maxHeartbeats 5000000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.KzgValidateG1.Image (riscvInstructions)
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes CodeLoaded byteLength instructionAt decodeSequence decodedBytes)
open LeanRV64D

def Operation.width : Operation → Nat
  | .baseline op => op.width
  | .loadUnsignedHalf .. => 4

private def halfword : Operation := .loadUnsignedHalf 6 9 2

private theorem halfword_site : Nonempty (DecodedBytes decodeChunk Operation.width riscvInstructions 0 48 halfword) := by
  have decoded : instructionAt (decodeSequence decodeChunk Operation.width (byteLength riscvInstructions)
      0 riscvInstructions) 48 = some halfword := by decide +kernel
  unfold instructionAt at decoded
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp found
  have site : entry = (48, halfword) :=
    Prod.ext (by simpa using List.find?_some selected) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some selected
  rw [site] at present
  exact decodedBytes scanned present

private theorem halfword_instruction (ast : instruction) (h : sailOperation (4, ast) = some halfword) :
    ast = .LOAD (2#12, .Regidx 9, .Regidx 6, true, 2) := by
  unfold sailOperation at h
  split at h
  next _ imm b d matched =>
    have equality := Option.some.inj h
    have ⟨dest, src, equal⟩ := Operation.loadUnsignedHalf.inj equality
    have encoded : imm = 2#12 := by
      have narrowed := congrArg (fun (value : BitVec 64) => value.setWidth 12) equal
      have back : (imm.signExtend 64).setWidth 12 = imm := by bv_decide
      change (imm.signExtend 64).setWidth 12 = 2#12 at narrowed
      rw [back] at narrowed
      exact narrowed
    cases b
    cases d
    simp only [index] at src dest
    simpa [encoded, src, dest] using matched
  next =>
    cases decoded : aesInstruction (4, ast) <;> simp [decoded, halfword] at h

theorem linked_halfword {base : Addr} {s : CPU} {m : Machine} (board : ScalarBoard m)
    (view : StateAgrees m s) (pc : s.pc = base + 48#64) (even : s.pc.toNat % 2 = 0)
    (image : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) base riscvInstructions)
    (place : ChunkCodePlacement riscvInstructions base s.mem)
    (data : RAMWindow (s.reg 9 + 2#64) 2) (aligned : (s.reg 9 + 2#64).toNat % 2 = 0)
    (allowed : s.mem.canRead (s.reg 9 + 2#64) 2 = true) :
    ∃ out, stepScalar.run m = .ok (some (.LOAD (2#12, .Regidx 9, .Regidx 6, true, 2))) out ∧
      StateAgrees out ((s.advance 4).put 6 ((s.mem.read16 (s.reg 9 + 2#64)).zeroExtend 64)) ∧
      SystemRegistersAgree m out := by
  obtain ⟨site⟩ := halfword_site
  obtain ⟨packed, fetch⟩ := place.site_fetch site pc even
  have index := (DecodedBytes.live_chunk site image).1
  have cert := kzgvalidateg1DecodeAtStarts m board.decode site.before.length
    (by rw [← Option.some.inj kzgvalidateg1DecodeStartsComplete]; exact List.mem_range.mpr index)
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site image pc packed cert
  rw [halfword_instruction ast projected] at decoded
  exact lhu_fetch_and_retire m s view board 9 6 2 fetch decoded data aligned allowed

#print axioms linked_halfword

end Crypto.KzgValidateG1.RISCV64
