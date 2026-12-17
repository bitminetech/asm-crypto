import Proofs.KzgG1Fft.ARMLaunch
import Proofs.KzgG1Fft.ARMOrdinary
import Proofs.KzgG1Fft.ARMTransfer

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
variable {w : Session} {a : Family w} {b : Bool} {op : Site} {u : State}
variable {es : Events} {S T : States} {v : Sample}

structure Child (a : Family w) (b : Bool) (op : Site) (c : Cursor) (u : State) (es : Events) (t : State) : Prop where
  run : a.path b u es t
  ready : w.Ready b t
  kept : Kept u t
  perm : ∀ p, (view t).perm p = (view u).perm p
  frame : Frame w.frame (op.dest w.req w.frame c) (view u) (view t)
  result : ChildResult w.req w.frame c (view u) (view t) op

structure Callees (a : Family w) : Prop where
  invoke : ∀ {c : Cursor} {U : States} (op : Site), (∀ b, w.Incoming b op c (U b)) →
    ∃ (es : Events) (T : States), 7 + es.length ≤ a.cost ∧ ∀ b, Child a b op c (U b) es (T b)

theorem Child.resume (h : Child a b op c u es t) (p : Launch w b op c s u)
    (input : Inputs w.req w.frame c (view s) v op) :
    w.At b t (afterCall c op) ∧ Applied w.req w.frame c op (view s) (view t) v := by
  have hc := p.incoming.valid
  have result := (input.pass w.layout hc p.store).apply h.frame h.result
  have out : Frame w.frame (op.dest w.req w.frame c) (view s) (view t) :=
    fun q hq hd => (h.frame q hq hd).trans (p.store q hq)
  have active := p.incoming.active.step h.ready (.child w.layout hc h.frame h.perm)
  exact ⟨⟨active,resume_mark p.start.mark p.pre (p.resume t h.kept)⟩,result.result,out⟩

theorem call (cs : Callees a) (op : Site) (v : Bool → Sample)
    (h : a.model.holds S (.args op c)) (hc : c.Valid w.req.k)
    (inp : ∀ b, Inputs w.req w.frame c (view (S b)) (v b) op) :
    ∃ T, a.model.Step S T ∧ a.model.holds T (afterCall c op) ∧
      ∀ b, Applied w.req w.frame c op (view (S b)) (view (T b)) (v b) := by
  let U : States := fun b => entered op (prepared op (S b))
  have p (b : Bool) : Launch w b op c (S b) (U b) :=
    launch (a.both h b) hc (v b) (inp b)
  obtain ⟨es,T,le,child⟩ := cs.invoke (U := U) op (fun b => (p b).incoming)
  have result (b : Bool) := (child b).resume (p b) (inp b)
  have l := a.both h false
  have r := a.both h true
  have eq := call_public op (l.pcEq r) (l.spEq r)
  have path := a.route (S := S) (T := U) (events := fun b => callEvents op (S b))
    (fun b => (p b).path) eq.1
  have run : a.model.path U es T := fun b => (child b).run
  exact ⟨T,⟨_,a.model.append path run,by rw [List.length_append];exact (Nat.add_le_add_right eq.2 _).trans le⟩,
    fun b => (result b).1,fun b => (result b).2⟩

theorem operations (cs : Callees a) : a.model.Operations :=
  ⟨fun c hc h => a.locate c hc h,fun op v h hc inp => call cs op v h hc inp,
    fun h hc => a.transfer _ h hc⟩

def budget (a : Family w) := Loop.stageBudget w.req.k w.req.k * (8 * a.cost)

theorem execute_stages (cs : Callees a)
    (start : ∀ b, w.At b (S b) (.phase (.guard 0 (w.req.n / 2))))
    (rev : ∀ b, Reversed w.req.state (view (w.entry b)) (view (S b)) w.req.k) :
    ∃ T es, a.model.path S es T ∧ es.length ≤ a.budget ∧
      ∀ b, w.At b (T b) (.phase .done) ∧ w.req.Result (view (w.entry b)) (view (T b)) := by
  have first : a.model.asLoop.Holds S w.req.k 0 := fun b =>
    (rev b).start (w.inputs b).data (w.inputs b).curve (a.model.roots b)
  have verified := Engine.steps a.ordinary (operations cs)
  obtain ⟨T,⟨es,path,size⟩,last,out⟩ := verified.outer (by have := w.layout.valid.bound;omega)
    (Nat.zero_add w.req.k) start first
  exact ⟨T,es,path,size,fun b => ⟨last b,Request.result (out b).1 (out b).2⟩⟩

#print axioms execute_stages
end Session.Family

end Crypto.Kzg.G1Fft.ARM64
