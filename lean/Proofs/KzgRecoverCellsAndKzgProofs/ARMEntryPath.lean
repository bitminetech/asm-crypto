import Proofs.KzgRecoverCellsAndKzgProofs.ARMRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.ARM64
open BatchResult (required)
open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance (savedLink)
variable {l : Layout} {v : Input} {s t : State} {c : Context}

structure Dispatch (c : Context) (l : Layout) (v : Input) (s : State) : Prop extends Reach c l v s where
  proceed : route v = .proceed

theorem Dispatch.lengths (h : Dispatch c l v s) :
    v.cells.size = v.indices.length ∧ 64 ≤ v.indices.length ∧ v.indices.length ≤ 128 := by
  have ok := decision v h.enough
  rw [h.proceed] at ok
  exact ok

attribute [local irreducible] pending screened guarded shortRun

theorem Start.paired (h : Start c l v s) (g : Start c l v t)
    (sp : s.sp = t.sp)
    (link : s.readReg64 .lr = t.readReg64 .lr) (ls : s.status = .Running) (lt : t.status = .Running) :
    ∃ u w log, Path c s log u ∧ Path c t log w ∧ log.length ≤ 35 ∧
      ((Stopped s u v ∧ Stopped t w v) ∨
       (Dispatch c l v s ∧ Dispatch c l v t ∧ u = screened s ∧ w = screened t)) := by
  by_cases small : v.capacity < required 0
  · have first := h.loaded.short h.entry small (h.short small).1 (h.short small).2
    have second := g.loaded.short g.entry small (g.short small).1 (g.short small).2
    have same := shortSame h.entry g.entry (h.loaded.pc.trans g.loaded.pc.symm) sp ((savedLink s).trans (link.trans (savedLink t).symm))
    rw [← same] at second
    exact ⟨_,_,_,first,second,by rw [(costs s).1];decide,
      .inl ⟨h.stopped small ls,g.stopped small lt⟩⟩
  have a := h.reach (Nat.le_of_not_lt small)
  have b := g.reach (Nat.le_of_not_lt small)
  by_cases good : route v = .proceed
  · obtain ⟨eq,bound⟩ := a.same b sp
    have second := b.screen.1
    rw [← eq] at second
    exact ⟨_,_,_,a.screen.1,second,by omega,.inr ⟨⟨a,good⟩,⟨b,good⟩,rfl,rfl⟩⟩
  obtain ⟨eq,bound⟩ := a.deniedSame b sp link good
  obtain ⟨first,left⟩ := a.denied good
  obtain ⟨second,right⟩ := b.denied good
  rw [← eq] at second
  exact ⟨_,_,_,first,second,bound,.inl ⟨a.stopped left,b.stopped right⟩⟩

#print axioms Dispatch.lengths
#print axioms Start.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
