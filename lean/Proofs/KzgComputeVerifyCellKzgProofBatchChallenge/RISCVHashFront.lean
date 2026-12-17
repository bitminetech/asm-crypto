import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHashEntry
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashWords
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashRestrict

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.HashEntry

open Crypto.Baseline (Address Region)
open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_read8 restricted_exec restricted_read)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (loaded)

variable {b : Buffers} {q : Request} {es : Array CellChallenge.Entry}
    {base : Address} {s : CPU} (a : HashEntry b q es base s)
    {stk : Region} {fixed : Region → Prop} {image : Image}
    (child : Nested b q stk fixed (frame s) (codeRegions image (base + 64#64) (work s)))
    (space : Allocation b q stk fixed)

noncomputable def clip (image : Image) := view (invocationScope image base a.entry) s

theorem load_reads (image : Image) : Loads (a.clip image) := by
  let sc := invocationScope image base a.entry
  have head : (⟨s.reg 11#5,8⟩ : Region) ∈ codeRegions image (base + 64#64) (work s) := by
    simp [codeRegions,work,show s.reg 11#5 + 8#64 - 8#64 = s.reg 11#5 by bv_omega]
  have word (p : Address) (addr : p ∈ [s.reg 10#5,s.reg 10#5 + 16#64,s.reg 11#5])
      (read : (Access.read p .double).permitted s.mem = true) :
      (Access.read p .double).permitted (restrictMem sc s.mem) = true := by
    have eq : (restrictMem sc s.mem).canRead p 8 = s.mem.canRead p 8 :=
      restricted_read (fun j hj => .inl (a.data.header_shared head p addr j hj))
    change (_ && (restrictMem sc s.mem).canRead p 8) = true
    rw [eq]
    exact read
  exact ⟨word (s.reg 10#5) (by simp) a.reads.commitments,word (s.reg 10#5 + 16#64) (by simp) a.reads.entries,
    word (s.reg 11#5) (by simp) a.reads.capacity⟩

include child space
theorem placement_clip :
    Crypto.RISCV64.SailPort.ChunkCodePlacement prefixBytes base (a.clip image).mem := by
  have pre : (⟨base,64⟩ : Region) ∈ codeRegions image (base + 64#64) (work s) := by
    simp [codeRegions,show base + 64#64 - 64#64 = base by bv_omega]
  have valid := (a.geometry child space).valid _ (List.mem_append_left _ (List.mem_append_right _ pre))
  refine ⟨a.placement.window,?_,a.placement.packed⟩
  have fit : byteLength prefixBytes + 2 ≤ 64 := by decide +kernel
  have held (j : Nat) (hj : j < byteLength prefixBytes + 2) :
      (invocationScope image base a.entry).protected (base + BitVec.ofNat 64 j) :=
    .inl ⟨_,List.mem_append_right _ pre,caller_region_contains_offset _ valid j (Nat.lt_of_lt_of_le hj fit)⟩
  exact (restricted_exec held).trans a.placement.executable

noncomputable def narrowed (child : Nested b q stk fixed (frame s) (codeRegions image (base + 64#64) (work s)))
    (space : Allocation b q stk fixed) : HashEntry b q es base (a.clip image) where
  data := a.data.restrict (invocationScope image base a.entry)
  pc := a.pc
  align := a.align
  room := a.room
  stackAligned := a.stackAligned
  link := a.link
  code := by
    unfold loaded
    simp only [clip,view_mem,restricted_read8]
    exact a.code
  placement := a.placement_clip child space
  reads := a.load_reads image

#print axioms narrowed
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.HashEntry
