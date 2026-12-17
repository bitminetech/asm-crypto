import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Views

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Buffers

open Crypto.Baseline (Region)
open Crypto.Kzg.CellChallenge (Entry Inputs Geometry)

structure Boundary (b : Buffers) (m : Nat) (code : List Region) (stack : Region) : Prop where
  valid : stack.Valid
  aligned : stack.base.toNat % 8 = 0
  scratch : b.scratch.Disjoint stack
  inputs : ∀ s ∈ b.shared, stack.Disjoint s
  images : ∀ r ∈ code, r = b.workHead m ∨
    (r.Valid ∧ b.scratch.Disjoint r ∧ stack.Disjoint r)

variable {b : Buffers} {q : Request} {code : List Region} {stack : Region}

theorem Ready.external (h : b.Ready q) (env : b.Boundary q.m code stack)
    {r : Region} (read : r ∈ (b.layout q.m q.n).shared) :
    r.Valid ∧ r.base.toNat % 8 = 0 ∧ stack.Disjoint r ∧
    ∀ w ∈ b.localWrites q.m q.n, w.Disjoint r := by
  rcases h.reads read with localRead|⟨v,a,s,sm,inside⟩
  · obtain ⟨v,a,inScratch⟩ := h.slices (List.mem_append_left _ localRead)
    exact ⟨v,a,fun p hp => env.scratch p ⟨inScratch p hp.2,hp.1⟩,fun _ wh => h.apart wh localRead⟩
  · refine ⟨v,a,fun p hp => env.inputs s sm p ⟨hp.1,inside p hp.2⟩,?_⟩
    intro w wh p hp
    exact (h.independent s sm).1 p
      ⟨(h.slices (List.mem_append_right _ wh)).2.2 p hp.1,inside p hp.2⟩

theorem Ready.readable (h : b.Ready q) (env : b.Boundary q.m code stack)
    {r : Region} (read : r ∈ (b.layout q.m q.n).shared ++ code) :
    r.Valid ∧ stack.Disjoint r ∧ ∀ w ∈ b.localWrites q.m q.n, w.Disjoint r := by
  rcases List.mem_append.mp read with data|other
  · obtain ⟨v,_,a,c⟩ := h.external env data
    exact ⟨v,a,c⟩
  rcases env.images r other with rfl|⟨v,s,t⟩
  · have localRead : b.workHead q.m ∈ b.localReads q.m := by simp [localReads]
    obtain ⟨v,_,inside⟩ := h.slices (List.mem_append_left _ localRead)
    exact ⟨v,fun p hp => env.scratch p ⟨inside p hp.2,hp.1⟩,fun _ wh => h.apart wh localRead⟩
  · exact ⟨v,t,fun _ wh p hp => s p ⟨(h.slices (List.mem_append_right _ wh)).2.2 p hp.1,hp.2⟩⟩

theorem Ready.geometry (h : b.Ready q) (env : b.Boundary q.m code stack)
    (es : Array Entry) (size : es.size = q.n)
    (limit : 48 + 48 * q.m + 2112 * q.n < 2^61) :
    Geometry ⟨q.commitments,es⟩ (b.layout q.m es.size) code b.field.base
      ((b.work q.m q.n).base + 8#64) stack := by
  have F : b.field ∈ b.localWrites q.m q.n := by simp [localWrites]
  have W : b.inner q.m q.n ∈ b.localWrites q.m q.n := by simp [localWrites]
  have field := h.slices (List.mem_append_right _ F)
  have work := h.slices (List.mem_append_right _ W)
  have writable : CellChallenge.exclusive ⟨q.commitments,es⟩ b.field.base
      ((b.work q.m q.n).base + 8#64) stack = [b.field,b.inner q.m q.n,stack] := by
    simp only [CellChallenge.exclusive,Inputs.work,CellChallenge.workspace,size,← inner_base]
    rfl
  have shared : CellChallenge.shared (args := ⟨q.commitments,es⟩)
      (b.layout q.m es.size) code = (b.layout q.m q.n).shared ++ code := by
    unfold CellChallenge.shared
    rw [size]
  constructor
  · rw [shared,writable]
    intro r hit
    rcases List.mem_append.mp hit with read|write
    · exact (h.readable env read).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at write
    rcases write with rfl|rfl|rfl
    exact field.1
    exact work.1
    exact env.valid
  · rw [writable,size]
    intro r hit
    rcases List.mem_append.mp hit with read|write
    · exact (h.external env read).2.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at write
    rcases write with rfl|rfl|rfl
    exact field.2.1
    exact work.2.1
    exact env.aligned
  · rw [shared,writable]
    intro w wh r read
    obtain ⟨_,sd,wd⟩ := h.readable env read
    simp only [List.mem_cons,List.not_mem_nil,or_false] at wh
    rcases wh with rfl|rfl|rfl
    exact wd _ F
    exact wd _ W
    exact sd
  · simp only [Inputs.work,CellChallenge.workspace,size,← inner_base]
    exact h.both
  · exact fun p hp => env.scratch p ⟨field.2.2 p hp.1,hp.2⟩
  · simp only [Inputs.work,CellChallenge.workspace,size,← inner_base]
    exact fun p hp => env.scratch p ⟨work.2.2 p hp.1,hp.2⟩
  · simpa only [Inputs.sha,CellChallenge.message_size,size] using limit

#print axioms Ready.geometry
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Buffers
