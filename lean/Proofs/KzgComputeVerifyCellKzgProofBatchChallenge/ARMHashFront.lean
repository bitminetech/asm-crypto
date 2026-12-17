import Proofs.KzgRootsOfUnity.Qualified.ARMInvocation
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashWords
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMHashEntry

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 19000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.HashEntry

open Crypto.Baseline (Address Region)
open Crypto.Kzg.CellChallenge.ARM64
open Crypto.Kzg.CellChallenge.ARM64.Qualified
open Crypto.Kzg.ComputeChallenge (stack_child)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Kzg.RootsOfUnity.Qualified.ARM64 (aligned_mask)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_read_of_bytes caller_outside_delta)

variable {b : Buffers} {q : Request} {es : Array CellChallenge.Entry}
    {base : Address} {s : Arm64.State} (a : HashEntry b q es base s)
    {stk : Region} {fixed : Region → Prop} {image : Image}
    (child : Nested b q stk fixed (frame s) (regions image base s))

include child

theorem front_grants (space : Allocation b q stk fixed)
    (read : ∀ p, (ownership b stk fixed).protected p → s.mem.canRead p 1 = true)
    (write : ∀ p, (ownership b stk fixed).exclusive p → s.mem.canWrite p 1 = true) :
    EntryGrants (a.entry.small (entryScope image a.entry)) := by
  let sc := entryScope image a.entry
  let v := a.entry.small sc
  have route := a.grants child
  have room : 96 ≤ s.sp.toNat := Nat.le_trans (by decide) a.room
  have sub : ∀ p, (stackRegion s.sp 96).Contains p → (frame s).Contains p := by
    have h := stack_child (used := 0) (depth := 96) a.room (by decide)
    simp only [BitVec.sub_zero] at h
    exact h
  have valid := stackRegion_valid _ _ room
  have grant (p : Address) (hit : (stackRegion s.sp 96).Contains p) : sc.exclusive p :=
    ⟨frame s,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),sub p hit⟩
  have rd (p : Address) (hit : sc.protected p) : v.mem.canRead p 1 = true :=
    restrict_byte_read hit (read p (route.protects p hit))
  have wr (p : Address) (hit : sc.exclusive p) : v.mem.canWrite p 1 = true :=
    restrict_byte_write hit (write p (route.exclusive p hit))
  refine ⟨?_,?_,?_,?_,?_⟩
  · change s.spAligned = true
    simp [Arm64.State.spAligned,aligned_mask a.stackAligned]
  · exact aligned_mask (stackRegion_aligned s.sp 96 a.stackAligned (by decide) room)
  · intro i
    exact caller_region_read v.mem _ valid (fun p h => rd p (.inr (grant p h)))
      (8 * i.val) 8 (by change _ ≤ 96;omega)
  · intro i
    exact caller_region_write v.mem _ valid (fun p h => wr p (grant p h))
      (8 * i.val) 8 (by change _ ≤ 96;omega)
  · intro p addr
    have head : (⟨s.readReg64 .x1,8⟩ : Region) ∈ regions image base s := by
      unfold regions codeRegions
      apply List.mem_cons_of_mem
      rw [show s.readReg64 .x1 + 8#64 - 8#64 = s.readReg64 .x1 by bv_omega]
      exact List.mem_cons_self
    have hit (j : Nat) (lt : j < 8) : sc.shared (p + BitVec.ofNat 64 j) :=
      a.data.header_shared head p addr j lt
    refine ⟨caller_read_of_bytes v.mem p 8 (fun j hj => rd _ (.inl (hit j hj))),?_⟩
    intro i
    apply caller_outside_delta _ valid
    intro inside
    obtain ⟨r,rmem,contains⟩ := hit i.val i.isLt
    exact (a.geometry child space).readWrite (frame s) (by simp [CellChallenge.exclusive])
      r rmem _ ⟨sub _ inside,contains⟩

#print axioms front_grants
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.HashEntry
