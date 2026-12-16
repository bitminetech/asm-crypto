import Proofs.KzgFft.X86ReversalPair

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

structure Admission (c : Context) : Prop where
  ready : Ready c c.entry
  live : Live c.entry
  inputs : c.req.Inputs (view c.entry)
  rev : ReversalImage c
  link : Link c
  calls : CanonicalCalls c

theorem Admission.opened (h : Admission c) : Opened c :=
  h.ready.opened h.inputs h.live h.calls

theorem Admission.launch (h : Admission c) : Dispatched c (atReversal c) :=
  h.opened.dispatch h.calls

def input (r : Request) (m : Arm64.Memory) := values r.state m (2^r.k)

theorem StageEntry.start (a : StageEntry c s) :
    At c (Edge.start.result s) (.phase (.guard 0 (c.req.n/2))) ∧
      Represents (cells c.req.state (view (Edge.start.result s))) (permute (input c.req (view c.entry))) := by
  obtain ⟨h,out⟩ := begin_stage a.running a.pc
  refine ⟨h,?_⟩
  intro i hi
  have l := a.running.active.ready.layout
  have b := l.state hi
  exact (scalar_same b.valid b.width (fun p hp => out p (l.apart p (.inr (l.valid.dataSlot hi p hp))))).trans (a.data i hi)

namespace Joint
variable {w : Joint} {s : States}

def initial (w : Joint) : States := fun i => (w.ctx i).entry
def sample (w : Joint) : Samples w.req.k := fun i => input w.req (view (w.ctx i).entry)
def introCost (k : Nat) := 25 + reversalCost k + 8

theorem reversed_pair (h : ∀ i, Admission (w.ctx i)) :
    ∃ t es, w.model.path w.initial es t ∧ es.length ≤ 25 + reversalCost w.req.k ∧
      ∀ i, StageEntry (w.ctx i) (t i) := by
  have l := h false
  have r := h true
  obtain ⟨eq,le⟩ := prefix_public w.agreement l.ready r.ready l.live r.live l.opened r.opened
  obtain ⟨u,v,es,p,q,cost,left,right⟩ := reverse_pair w.agreement l.launch r.launch l.rev r.rev
  refine ⟨fun i => if i then v else u,prefixEvents (w.ctx false) ++ es,?_,?_,?_⟩
  · intro i
    cases i
    · exact l.launch.path.append p
    · rw [eq];exact r.launch.path.append q
  · rw [List.length_append];exact Nat.add_le_add le cost
  · intro i;cases i
    · exact left
    · exact right

attribute [local irreducible] Edge.result

theorem first_stage (h : ∀ i, Admission (w.ctx i)) :
    ∃ t es, w.model.path w.initial es t ∧ es.length ≤ introCost w.req.k ∧
      w.model.asLoop.atPhase t (.guard 0 (2^w.req.k/2)) ∧
      w.model.asLoop.Holds t (fun i => permute (w.sample i)) := by
  obtain ⟨u,es,p,cost,a⟩ := reversed_pair h
  have z (i : Bool) := (a i).start
  obtain ⟨fs,q,bound⟩ := matched (s := u) (w := w) .start (fun i => (a i).running)
    (fun i => (a i).pc) (fun i => (z i).1.running) (by
      rw [(z false).1.pc,(z true).1.pc,w.agreement.base,w.agreement.req])
  refine ⟨_,_,w.model.append p q,?_,?_,?_⟩
  · rw [List.length_append];exact Nat.add_le_add cost bound
  · intro i
    have hi := (z i).1
    rw [w.req_eq] at hi
    exact hi
  · intro i
    have hi := (z i).2
    rw [w.req_eq] at hi
    exact hi

def throughCost (k : Nat) := introCost k + Loop.loopBudget k * (6 * limit)

theorem computed (h : ∀ i, Admission (w.ctx i)) :
    ∃ t es, w.model.path w.initial es t ∧ es.length ≤ throughCost w.req.k ∧ ∀ i, Answer (w.ctx i) (t i) := by
  obtain ⟨u,es,p,cost,first,rep⟩ := first_stage h
  obtain ⟨t,⟨fs,q,le⟩,done,out⟩ := w.body.complete (x := w.sample) first rep
  have path := w.model.append p q
  refine ⟨t,es ++ fs,path,?_,?_⟩
  · rw [List.length_append];exact Nat.add_le_add cost le
  · intro i
    have endAt : At (w.ctx i) (t i) (.phase .done) := done i
    have ans : Represents (cells (w.ctx i).req.state (view (t i)))
        (transform (input (w.ctx i).req (view (w.ctx i).entry))
          (values (w.ctx i).req.roots (view (w.ctx i).entry) (2^(w.ctx i).req.k)) (w.ctx i).req.inverse) := by
      rw [w.req_eq];exact out i
    exact ⟨endAt,endAt.running.active.saved_ok (h i).opened.init,Request.output (h i).inputs ans,by
      rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro j
      have eq := (path i).keeps_unwritable _ ((h i).link.frozen j.val j.isLt)
      change (t i).mem.read _ = (w.ctx i).entry.mem.read _ at eq
      simp only [byteView,Arm64.Memory.ofFn,eq]⟩

#print axioms computed
end Joint
end Crypto.Kzg.Fft.X86_64
