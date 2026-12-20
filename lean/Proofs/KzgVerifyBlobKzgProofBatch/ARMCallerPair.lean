import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerColumns

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Records (Context Events)


open Entrance (Entry Matched Same opened)
attribute [local irreducible] cpu Entrance.cpu opened first
variable {ctx : Context} {s t u z : State} {v : Input} {e : Events}

open Crypto.BlsMillerLoop (Unchanged)
variable {l : Caller.Layout}

structure Early (ctx : Context) (l : Caller.Layout) (v : Input) (s : State)
    (e : Events) (t : State) : Prop where
  run : Entrance.Run ctx v s e t false
  restored : Entrance.Restoration s t
  out : Unchanged s.mem t.mem l.out
  scratch : Unchanged s.mem t.mem (l.scratch v)
  sources : ∀ i, Unchanged s.mem t.mem (l.source i)
  outside : ∀ q, ¬(frame s).full.Contains q → t.mem.cells q = s.mem.cells q

theorem Setup.early (h : Setup ctx l v s) (r : Entrance.Run ctx v s e t false) :
    Early ctx l v s e t := by
  cases r.result with
  | rejected _ restore =>
    have keep : ∀ q, ¬(frame s).full.Contains q → t.mem.cells q = s.mem.cells q := by
      rw [restore.mem]
      have bounds := split h.space.room
      exact fun q miss => (saved (s := s)).outside bounds.savedValid q (mt (bounds.savedIn q) miss)
    exact ⟨r,restore,fun q hit => keep q (fun loc => h.space.out q ⟨loc,hit⟩),
      fun q hit => keep q (fun loc => h.space.scratch q ⟨loc,hit⟩),
      fun i q hit => keep q (fun loc => h.space.inputs i q ⟨loc,hit⟩),keep⟩

theorem Setup.pair (h : Setup ctx l v s) (g : Setup ctx l v t)
    (stack : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr) :
    (∃ e u z, Early ctx l v s e u ∧ Early ctx l v t e z) ∨
    (Launch ctx l v s ∧ Launch ctx l v t ∧
      Columns l v (first s) ∧ Columns l v (first t) ∧ ∃ e, Route ctx v s e ∧ Route ctx v t e) := by
  have same := h.public g stack link
  obtain ⟨e,i,j,k,left,right⟩ := h.front.entry.pair g.front.entry same
  cases k
  · exact .inl ⟨e,i,j,h.early left,g.early right⟩
  obtain ⟨_,a,sa⟩ := h.front.next left
  obtain ⟨_,b,sb⟩ := g.front.next right
  have arg : Entrance.snapshot i = Entrance.snapshot j := by
    rw [sa,sb]
    have eq := (h.front.entry.public g.front.entry same).args
    rw [h.front.entry.toSave.preserves.args,g.front.entry.toSave.preserves.args] at eq
    exact eq
  have logEq := (fromEntry h.front.entry left a).trace (fromEntry g.front.entry right b)
    (congrArg Entrance.Snapshot.stack arg) (congrArg Entrance.Snapshot.blobs arg)
    (congrArg Entrance.Snapshot.keys arg) (congrArg Entrance.Snapshot.proofs arg)
  refine .inr ⟨h.launch left,g.launch right,h.columns left,g.columns right,_,
    route h.front.entry left a,?_⟩
  rw [logEq]
  exact route g.front.entry right b

#print axioms Setup.early
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
