import Proofs.KzgG1Fft.X86Transition

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

namespace Session.Family
variable {w : Session} (a : Family w) {S : States}

theorem combine {α : Type} {s t u v : List α} {m n : Nat}
    (h : s = t ∧ s.length = m) (g : u = v ∧ u.length = n) :
    s ++ u = t ++ v ∧ (s ++ u).length = m + n :=
  ⟨congrArg₂ List.append h.1 g.1, by rw [List.length_append,h.2,g.2]⟩

theorem package {T : States} {events : Bool → Events} {q : Boundary} {n : Nat}
    (path : ∀ b, Transition w b (S b) (events b) (T b) q)
    (same : events false = events true ∧ (events false).length = n) (small : n ≤ 100) :
    ∃ U, a.model.Step S U ∧ a.model.holds U q ∧ a.model.Local S U :=
  ⟨T,a.step (events := events) (fun b => (path b).path) same small,
    fun b => (path b).after,fun b => (path b).localData⟩


theorem opened {s : States} {d m : Nat} (h : a.model.holds s (.phase (.guard d m))) (pos : 0 < m) (fit : m < 2^64) :
    ∃ t, a.model.Step s t ∧ a.model.holds t (.phase (.butterfly d m 0)) ∧ a.model.Local s t := by
    have u (b : Bool) := open_path (a.both h b) pos fit
    have l := a.both h false
    have r := a.both h true
    have same := stageGuard_public (l.pcEq r) (l.spEq r) l.mark.regs.live r.mark.regs.live
    have last := reset_public ((u false).2.2.trans (u true).2.2.symm) ((u false).2.1.stack.trans (u true).2.1.stack.symm) (u false).2.1.live (u true).2.1.live
    have eq : openEvents (s false) = openEvents (s true) ∧ (openEvents (s false)).length = 3 :=
      combine same last
    exact a.package (S := s) (T := fun b => openStage (s b))
      (events := fun b => openEvents (s b))
      (fun b => (u b).1) eq (by decide)
theorem advanced {s : States} {d m : Nat} (h : a.model.holds s (.phase (.nextStage d m))) (fit : m < 2^64) :
    ∃ t, a.model.Step s t ∧ a.model.holds t (.phase (.guard (d+1) (m/2))) ∧ a.model.Local s t := by
    have u (b : Bool) := advance_path (a.both h b) fit
    have l := a.both h false
    have r := a.both h true
    have same := stageNext_public (l.pcEq r) (l.spEq r) l.mark.regs.live r.mark.regs.live
    exact a.package (S := s) (T := fun b => execute stageNext (s b))
      (events := fun b => parentTrace stageNext (s b))
      (fun b => (u b)) same (by decide)
theorem finished {s : States} (h : a.model.holds s (.phase (.guard w.req.k 0))) :
    ∃ t, a.model.Step s t ∧ a.model.holds t (.phase .done) ∧ a.model.Local s t := by
    have u (b : Bool) := finish_path (a.both h b)
    have l := a.both h false
    have r := a.both h true
    have same := stageGuard_public (l.pcEq r) (l.spEq r) l.mark.regs.live r.mark.regs.live
    exact a.package (S := s) (T := fun b => execute stageGuard (s b))
      (events := fun b => parentTrace stageGuard (s b))
      (fun b => (u b)) same (by decide)
theorem following {s : States} {c : Cursor} (h : a.model.holds s (.latch c)) (hc : c.Valid w.req.k) :
    ∃ t, a.model.Step s t ∧ a.model.holds t (.phase (nextPair w.req.k c.d c.m c.j)) ∧ a.model.Local s t := by
    have u (b : Bool) := pair_path (a.both h b) hc
    have l := a.both h false
    have r := a.both h true
    have same := pairNext_public (l.pcEq r) (l.spEq r) l.mark.regs.live r.mark.regs.live
    exact a.package (S := s) (T := fun b => execute pairNext (s b))
      (events := fun b => parentTrace pairNext (s b))
      (fun b => (u b)) same (by decide)

theorem locate (c : Cursor) (hc : c.Valid w.req.k)
    (h : a.model.holds S (.phase (.butterfly c.d c.m c.j))) :
    ∃ T, a.model.Step S T ∧ a.model.holds T (.args .canonical c) ∧ a.model.Local S T ∧
      ∀ b, Crypto.Kzg.BatchInverse.residue (a.model.memory T b) (factor w.req c).base =
        Crypto.Kzg.FrInverse.encodeValue (a.model.roots b c.root) := by
  have u (b : Bool) := select_path hc (a.both h b)
  have l := a.both h false
  have r := a.both h true
  have same := indices_public (l.pcEq r) (l.spEq r) l.mark.regs.live r.mark.regs.live
  obtain ⟨t,run,here,keep⟩ := a.package (S := S) (T := fun b => execute indices (S b))
    (events := fun b => parentTrace indices (S b)) (fun b => u b) same (by decide)
  exact ⟨t,run,here,keep,fun b => (a.both here b).active.intact.root w.layout (w.inputs b) hc⟩

theorem ordinary : a.model.Ordinary := ⟨a.opened,a.advanced,a.finished,a.following⟩

#print axioms ordinary
#print axioms locate
end Session.Family

end Crypto.Kzg.G1Fft.X86_64
