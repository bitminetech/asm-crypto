import Proofs.KzgG1Fft.RISCVSession

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

namespace Session
variable {w : Session} {b : Bool} {p q : Boundary} {es : Events} {S T : States}

/-- A replay over the parent image embeds into the replay over the linked family. -/
structure Family (w : Session) where
  path : Bool → CPU → Events → CPU → Prop
  embed : ∀ {b s es t}, w.Parent b s es t → path b s es t
  append : ∀ {b s es t fs u}, path b s es t → path b t fs u → path b s (es ++ fs) u
  cost : Nat
  enough : 100 ≤ cost

namespace Family

variable (a : Family w)
def model : Engine w.req w.frame States (List Access) where
  layout := w.layout
  src := fun b => cells w.req.state (view (w.entry b))
  roots := fun b => factors w.req.roots (view (w.entry b))
  memory := fun s b => view (s b)
  holds := fun s p => ∀ b, w.At b (s b) p
  path := fun s es t => ∀ b, a.path b (s b) es (t b)
  append := fun u v b => a.append (u b) (v b)
  cost := a.cost

theorem both (h : a.model.holds S p) (b : Bool) : w.At b (S b) p := h b

theorem route {events : Bool → Events}
    (run : ∀ b, w.Parent b (S b) (events b) (T b)) (eq : events false = events true) :
    a.model.path S (events false) T := by
  intro b
  cases b
  · exact a.embed (b := false) (run false)
  · rw [eq]
    exact a.embed (b := true) (run true)

theorem step {events : Bool → Events} {n : Nat}
    (run : ∀ b, w.Parent b (S b) (events b) (T b))
    (same : events false = events true ∧ (events false).length = n) (small : n ≤ 100) :
    a.model.Step S T :=
  ⟨_,a.route run same.1,by rw [same.2];exact small.trans a.enough⟩

end Family

structure Transition (w : Session) (b : Bool) (s : CPU) (es : Events) (t : CPU) (q : Boundary) : Prop where
  path : w.Parent b s es t
  after : w.At b t q
  localData : Crypto.Kzg.BatchInverse.Outside w.frame.area (view s) (view t)

theorem transition (act : w.Active b s) (path : w.Parent b s es t)
    (result : Mark w.req w.frame w.base t q ∧ t.mem = s.mem) :
    Transition w b s es t q := by
  exact ⟨path,⟨act.same path result.2,result.1⟩,by unfold view;rw [result.2];exact fun _ _ => rfl⟩

theorem advance_path (h : w.At b s (.phase (.nextStage d m))) (fit : m < 2^64) :
    Transition w b s (observations stageNext s) (execute stageNext s) (.phase (.guard (d+1) (m/2))) := by
  have z := advance_mark h.mark fit
  exact transition h.active (h.active.ready.path fragments.stageNextOK h.mark.pc stageNext_grants) z

theorem finish_path (h : w.At b s (.phase (.guard w.req.k 0))) :
    Transition w b s (observations stageGuard s) (execute stageGuard s) (.phase .done) := by
  have z := finish_mark h.mark
  exact transition h.active (h.active.ready.path fragments.stageGuardOK h.mark.pc stageGuard_grants) z

theorem pair_path (h : w.At b s (.latch c)) (hc : c.Valid w.req.k) :
    Transition w b s (observations pairNext s) (execute pairNext s) (.phase (nextPair w.req.k c.d c.m c.j)) := by
  have z := pair_mark h.mark w.layout.valid hc
  exact transition h.active (h.active.ready.path fragments.pairNextOK h.mark.pc pairNext_grants) z

def openStage (s : CPU) := execute reset (execute stageGuard s)
def openEvents (s : CPU) := observations stageGuard s ++ observations reset (execute stageGuard s)

theorem open_path (h : w.At b s (.phase (.guard d m))) (pos : 0 < m) (fit : m < 2^64) :
    Transition w b s (openEvents s) (openStage s) (.phase (.butterfly d m 0)) ∧
    Registers w.req w.frame (execute stageGuard s) ∧ (execute stageGuard s).pc = w.base + 58#64 := by
  obtain ⟨g,pc,mem,z,same⟩ := reset_mark h.mark pos fit
  have first := h.active.ready.path fragments.stageGuardOK h.mark.pc stageGuard_grants
  have a := h.active.same first mem
  have last := a.ready.path fragments.resetOK pc reset_grants
  exact ⟨transition h.active (first.append last) ⟨z,same.trans mem⟩,g,pc⟩

theorem select_path (hc : c.Valid w.req.k)
    (h : w.At b s (.phase (.butterfly c.d c.m c.j))) :
    Transition w b s (observations indices s) (execute indices s) (.args .canonical c) := by
  obtain ⟨z,out,saved⟩ := select_mark h.mark w.layout hc
  have a := h.active.ready
  have path := a.path fragments.indicesOK h.mark.pc indices_grants
  exact ⟨path,⟨h.active.step (a.keep path) (.stack out (local_perm (b := b) (w := w) path) saved),z⟩,out⟩

#print axioms select_path
end Session

end Crypto.Kzg.G1Fft.RISCV64
