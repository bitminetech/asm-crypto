import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVValidator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)

variable {s v u : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop} {base : Address}
  {es : Array CellChallenge.Entry}
open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.RISCV64 (Access)

theorem AccessRights.word {stk : Region} (h : AccessRights b stk fixed u) {r : Region}
    (valid : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (inside : ∀ p, r.Contains p → b.scratch.Contains p)
    (off : Nat) (even : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted u.mem = true := by
  change ((_ == 0) && u.mem.canRead _ 8) = true
  rw [Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,caller_region_read _ r valid
    (fun p hit => h.read p (.inr (.inr (.inl (inside p hit))))) _ _ fits⟩
  change (r.base + BitVec.ofNat 64 off).toNat % 8 = 0
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Launch.transcript (h : Launch s v u .hash base) (_a : EntryData s b q fixed)
    (data : Transcript.Loaded b q es v.mem (v.reg 10#5) (v.reg 11#5) (v.reg 12#5)) :
    Transcript.Loaded b q es u.mem (u.reg 10#5) (u.reg 11#5) (u.reg 12#5) := by
  rw [h.first,h.second,h.third,h.memory]
  exact data

theorem Launch.digest (h : Launch s v u .hash base) (a : EntryData s b q fixed)
    (data : Transcript.Loaded b q es v.mem (v.reg 10#5) (v.reg 11#5) (v.reg 12#5))
    (align : (CallSite.hash.target base).toNat % 8 = 0)
    (ret : (CallSite.hash.link base).toNat % 2 = 0)
    (rom : loaded prefixBytes (CallSite.hash.target base) u)
    (place : ChunkCodePlacement prefixBytes (CallSite.hash.target base) u.mem)
    (rights : AccessRights b (stack s) fixed u) :
    HashEntry b q es (CallSite.hash.target base) u := by
  have d := h.transcript a data
  obtain ⟨valid,aligned,inside⟩ := d.ready.slices (r := b.request)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  obtain ⟨val,al,sub⟩ := d.ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  refine ⟨d,h.pc,align,Nat.le_trans (by decide) h.frame.room,h.frame.align,by rw [h.link];exact ret,
    rom,place,?_,?_,?_⟩
  · rw [d.requestPtr]
    simpa using rights.word valid aligned inside 0 (by decide) (by change _ ≤ 56;decide)
  · rw [d.requestPtr]
    exact rights.word valid aligned inside 16 (by decide) (by change _ ≤ 56;decide)
  · rw [d.scratchPtr]
    simpa using rights.word val al sub 0 (by decide) (by change _ ≤ 8;decide)

#print axioms Launch.digest
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
