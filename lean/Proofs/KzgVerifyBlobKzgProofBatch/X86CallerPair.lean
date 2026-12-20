import Proofs.KzgVerifyBlobKzgProofBatch.X86CallerColumns

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Records (Context Events)


open Entrance (Entry Matched Same opened)
attribute [local irreducible] cpu Entrance.cpu opened first
variable {ctx : Context} {s t u z : Cpu} {v : Input} {e : Events}
open Crypto.X86_64 (byteView)
open Crypto.BlsMillerLoop (Unchanged)
variable {l : Caller.Layout}

structure Early (ctx : Context) (l : Caller.Layout) (v : Input) (s : Cpu)
    (e : Events) (t : Cpu) : Prop where
  run : Entrance.Run ctx v s e t false
  restored : Entrance.Restoration s t
  out : Unchanged (byteView s.mem) (byteView t.mem) l.out
  scratch : Unchanged (byteView s.mem) (byteView t.mem) (l.scratch v)
  sources : ∀ i, Unchanged (byteView s.mem) (byteView t.mem) (l.source i)
  outside : ∀ q, ¬(frame s).full.Contains q → (byteView t.mem).cells q = (byteView s.mem).cells q

theorem Setup.early (h : Setup ctx l v s) (r : Entrance.Run ctx v s e t false) :
    Early ctx l v s e t := by
  cases r.result with
  | rejected _ restore =>
    have keep : ∀ q, ¬(frame s).full.Contains q → (byteView t.mem).cells q = (byteView s.mem).cells q := by
      rw [restore.mem]
      have bounds := split h.space.room
      exact fun q miss => (saved (s := s)).outside bounds.savedValid q (mt (bounds.savedIn q) miss)
    exact ⟨r,restore,fun q hit => keep q (fun loc => h.space.out q ⟨loc,hit⟩),
      fun q hit => keep q (fun loc => h.space.scratch q ⟨loc,hit⟩),
      fun i q hit => keep q (fun loc => h.space.inputs i q ⟨loc,hit⟩),keep⟩

theorem Setup.pair (h : Setup ctx l v s) (g : Setup ctx l v t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    (∃ e u z, Early ctx l v s e u ∧ Early ctx l v t e z) ∨
    (Launch ctx l v s ∧ Launch ctx l v t ∧
      Columns l v (first s) ∧ Columns l v (first t) ∧ ∃ e, Route ctx v s e ∧ Route ctx v t e) := by
  have same := h.public g stack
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
