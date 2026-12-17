import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HashEntry
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashWords
import Proofs.KzgComputeChallenge.X86HashAdmission

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.HashEntry

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard
open Crypto.BlsG1Mul.Standard.X86_64 (clippedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.X86_64 (DataByte)

variable {b : Buffers} {q : Request} {es : Array CellChallenge.Entry}
    {base : Address} {auth : Authority} {s : X86.Cpu}
    (a : HashEntry b q es base auth s)
    {stk : Region} {fixed : Region → Prop} {image : Image}
    (child : Nested b q stk fixed (frame s) (entryRegions image base s))
    (space : Allocation b q stk fixed)

def clip (image : Image) :=
  let sc := entryScope image base a.entry
  clippedAuthority auth sc sc.protected

theorem workHead (image : Image) :
    (⟨s.regs.get .rsi,8⟩ : Region) ∈ entryRegions image base s := by
  simp [entryRegions]
  exact .inl (by bv_omega)

include child space

include a in
theorem separate_link : (returnSlot s).Disjoint (frame s) := by
  have g := a.geometry child space
  have hit : returnSlot s ∈ entryRegions image base s := by simp [entryRegions]
  exact fun p h => g.readWrite (frame s) (by simp [CellChallenge.exclusive])
    (returnSlot s) (List.mem_append_right _ hit) p h.symm

theorem front_code : CodeAuthority prefixBytes base (a.clip image) := by
  have g := a.geometry child space
  have pre : (⟨base,64⟩ : Region) ∈ entryRegions image base s := by
    simp [entryRegions]
    exact .inl (by bv_omega)
  have valid := g.valid _ (List.mem_append_left _ (List.mem_append_right _ pre))
  refine ⟨?_,fun p ex wr => a.text.separate p ex.1 wr.1⟩
  intro j hj
  have fit : byteLength prefixBytes ≤ 64 := by decide +kernel
  exact ⟨(a.text.code j hj).1,(a.text.code j hj).2,.inl
    ⟨_,List.mem_append_right _ pre,caller_region_contains_offset _ valid j (Nat.lt_of_lt_of_le hj fit)⟩⟩

theorem link_read : Read (a.clip image) (s.regs.get .rsp) := by
  have hit : returnSlot s ∈ entryRegions image base s := by simp [entryRegions]
  have valid := (a.geometry child space).valid _ (List.mem_append_left _ (List.mem_append_right _ hit))
  intro p mem
  refine ⟨(a.linkage p mem).1,(a.linkage p mem).2,.inl ⟨_,List.mem_append_right _ hit,?_⟩⟩
  obtain ⟨j,lt,rfl⟩ := mem
  exact caller_region_contains_offset _ valid j lt

omit child space in
theorem read_clip (image : Image) (p : Address)
    (addr : p ∈ [s.regs.get .rdi,s.regs.get .rdi + 16#64,s.regs.get .rsi])
    (read : Read auth p) : Read (a.clip image) p := by
  intro x mem
  refine ⟨(read x mem).1,(read x mem).2,.inl ?_⟩
  obtain ⟨j,lt,rfl⟩ := mem
  exact a.data.header_shared (workHead (s := s) (base := base) image) p addr j lt

def narrowed (child : Nested b q stk fixed (frame s) (entryRegions image base s))
    (space : Allocation b q stk fixed) : HashEntry b q es base (a.clip image) s :=
  ⟨a.data,a.pc,a.align,a.room,a.stackAligned,a.link,a.live,a.target,a.direction,a.code,
    a.front_code child space,
    a.read_clip image _ (by simp) a.commitments,
    a.read_clip image _ (by simp) a.entries,
    a.read_clip image _ (by simp) a.capacity,a.link_read child space⟩

#print axioms narrowed
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.HashEntry
