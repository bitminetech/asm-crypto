import Proofs.BlsEthAggregatePubkeys.ARMFinish
import Proofs.BlsEthAggregatePubkeys.ARMArgs

namespace Crypto.BlsEthAggregatePubkeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG1Double (pointValue coordinates)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

structure SamePublic (s t : State) : Prop where
  stack : s.sp = t.sp
  source : listBase s = listBase t
  dest : (output s).base = (output t).base
  shape : header s = header t
  keys : list s = list t
  link : s.readReg64 .lr = t.readReg64 .lr

variable {base : Address} {s t u v : State}

theorem Resources.first (r : Resources base s) : Launched base s (launch base s) :=
  launch_effect base s r.pc r.aligned r.frameAligned r.writable

theorem Resources.headerEq (r : Resources base s) :
    BlsAggregateKeys.ARM64.header (launch base s) = header s := by
  unfold BlsAggregateKeys.ARM64.header BlsAggregateKeys.ARM64.listBase
  rw [r.first.input]
  exact r.inputValid.read_eq (fun p hit => r.first.outside r.good p
    (fun w => r.stackSeparate p w (.inr (.inl hit))))

theorem Resources.listEq (r : Resources base s) :
    BlsAggregateKeys.ARM64.list (launch base s) = list s := by
  rw [BlsAggregateKeys.ARM64.list,r.headerEq]
  exact r.inputValid.keys_eq (fun p hit => r.first.outside r.good p
    (fun w => r.stackSeparate p w (.inr (.inl hit))))

theorem same_aggregate (a : Resources base s) (b : Resources base t) (same : SamePublic s t) :
    BlsAggregateKeys.ARM64.Public (launch base s) (launch base t) := by
  have sp : (layoutAt s).low = (layoutAt t).low := by rw [layoutAt,layoutAt,same.stack]
  exact ⟨a.first.pc.trans b.first.pc.symm,a.first.stack.trans (sp.trans b.first.stack.symm),
    a.first.input.trans (same.source.trans b.first.input.symm),a.first.point.trans (sp.trans b.first.point.symm),
    a.headerEq.trans (same.shape.trans b.headerEq.symm),a.listEq.trans (same.keys.trans b.listEq.symm),
    a.first.link.trans b.first.link.symm⟩

structure Aggregated (base : Address) (s u : State) : Prop where
  pc : u.pc = base+44#64
  code : u.readReg64 .x0 = status (list s)
  stack : u.sp = (layoutAt s).low
  live : u.status = .Running
  dest : u.readReg64 .x20 = s.readReg64 .x1
  value : ∀ p, BlsAggregateKeys.reference (list s) = .ok p →
    pointValue u.mem (layoutAt s).low = coordinates p
  frame : ∀ p, ¬(layoutAt s).area.Contains p → u.mem.cells p = s.mem.cells p
  saved : ∀ p, (layoutAt s).savedArea.Contains p → u.mem.cells p = (launch base s).mem.cells p

theorem after_aggregate (r : Resources base s)
    (h : BlsAggregateKeys.ARM64.Result (launch base s) u) : Aggregated base s u := by
  have g := r.good
  have src := r.first
  have outputEq : BlsAggregateKeys.ARM64.output (launch base s) =
      (⟨(layoutAt s).low,144⟩ : Crypto.Baseline.Region) := by
    rw [BlsAggregateKeys.ARM64.output,src.point]
  have area : (BlsAggregateKeys.ARM64.layoutAt (launch base s)).area = (layoutAt s).callee := by
    rw [BlsAggregateKeys.ARM64.layoutAt,src.stack,Stack.callee_eq];rfl
  have kept (p) (off : ¬(layoutAt s).callee.Contains p)
      (away : ¬(⟨(layoutAt s).low,144⟩ : Crypto.Baseline.Region).Contains p) :=
    h.post.frame p (by rw [area];exact off) (by rw [outputEq];exact away)
  have dest : u.readReg64 .x20 = (launch base s).readReg64 .x20 := h.saved 3
  refine ⟨h.pc.trans src.link,h.status.trans ?_,h.stackRestored.trans src.stack,h.live,
    dest.trans src.output,?_,?_,?_⟩
  · rw [r.listEq,status_eq]
  · intro p ok
    have w := h.post.value p (by rw [r.listEq];exact ok)
    rw [outputEq] at w;exact w
  · intro p away
    exact (kept p (fun hit => away (g.inside 0 3168 (by change _ ≤ 3408;decide) p hit))
      (fun hit => away (g.acc_inside p hit))).trans (src.outside g p away)
  · intro p hit
    exact kept p (fun x => g.separate 0 3168 3312 96 (by decide) (by change _ ≤ 3408;decide) p ⟨x,hit⟩)
      (fun x => g.acc_saved p ⟨x,hit⟩)

def childBound (s : State) := (list s).length * BlsAggregateKeys.ARM64.roundBound + 64

theorem aggregate_pair (a : Resources base s) (b : Resources base t) (same : SamePublic s t) :
    ∃ e u v, LinkedExecution (imageAt base) (launch base s) e u ∧
      LinkedExecution (imageAt base) (launch base t) e v ∧ e.length ≤ childBound s ∧
      Aggregated base s u ∧ Aggregated base t v ∧
      BlsG1Compress.ARM64.Platform (launch base s) u ∧ BlsG1Compress.ARM64.Platform (launch base t) v := by
  obtain ⟨u,v,e,l,r,n,h,k⟩ := BlsAggregateKeys.ARM64.paired_serial a.aggregate b.aggregate (same_aggregate a b same)
  rw [a.first.pc] at l
  rw [b.first.pc] at r
  rw [BlsAggregateKeys.ARM64.instructionBound,a.listEq] at n
  exact ⟨e,u,v,embed_aggregate l,embed_aggregate r,n,after_aggregate a h,after_aggregate b k,
    BlsAggregateKeys.ARM64.path_platform l,BlsAggregateKeys.ARM64.path_platform r⟩

end Crypto.BlsEthAggregatePubkeys.ARM64
