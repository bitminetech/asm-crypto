import Proofs.KzgG1Fft.ARMWordPath

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

namespace Session.Family
variable {w : Session} (a : Family w) {S T : States}

def series (c : Cursor) (hc : c.Valid w.req.k) : Transfer States InstructionObservation where
  src := buffer w.frame
  dst := loSlot w.req c
  memory := fun s b => view (s b)
  atWord := fun s i => ∀ b, w.Copying b (s b) c i
  path := a.model.path
  append := a.model.append
  step := by
    intro i s hi h
    have u (b : Bool) := (h b).advance hc hi
    have equal := (h false).public (h true) hc hi
    exact ⟨fun b => runDecoded copy (s b),_,
      a.route (S := s) (T := fun b => runDecoded copy (s b)) (events := fun b => decodedEvents copy (s b))
        (fun b => (u b).1) equal.1,le_of_eq equal.2,fun b => (u b).2.1,fun b => (u b).2.2⟩

theorem transfer (c : Cursor) (h : a.model.holds S (.copy c)) (hc : c.Valid w.req.k) :
    ∃ T, a.model.Step S T ∧ a.model.holds T (.latch c) ∧
      ∀ b, Copied (buffer w.frame) (loSlot w.req c) (a.model.memory S b) (a.model.memory T b) := by
  have u (b : Bool) := begin_transfer (a.both h b)
  have l := a.both h false
  have r := a.both h true
  have same := copyStart_public (l.pcEq r) (l.spEq r)
  let t : States := fun b => runDecoded copyStart (S b)
  have beginPath := a.route (S := S) (T := t) (events := fun b => decodedEvents copyStart (S b))
    (fun b => (u b).1) same.1
  have x := w.layout.work
  have y := w.layout.data hc.lo
  obtain ⟨v,es,path,bound,done,moved⟩ := (a.series c hc).complete (s := t)
    (fun b => (u b).2.1) x.valid y.valid x.width y.width (w.layout.away 144 144 (by decide) hc.lo)
  refine ⟨v,⟨_,a.model.append beginPath path,?_⟩,?_,?_⟩
  · rw [List.length_append,same.2]
    exact le_trans (by omega : _ ≤ 100) a.enough
  · intro b
    have last : w.Copying b (v b) c 18 := done b
    exact ⟨last.active,last.mark.finish⟩
  · intro b
    have ans : Copied (buffer w.frame) (loSlot w.req c)
        (view (runDecoded copyStart (S b))) (view (v b)) := moved b
    rw [(u b).2.2] at ans
    exact ans

#print axioms transfer
end Session.Family

end Crypto.Kzg.G1Fft.ARM64
