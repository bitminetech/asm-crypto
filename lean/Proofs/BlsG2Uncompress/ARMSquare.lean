import Proofs.BlsG2Uncompress.ARMSquareAdmission

set_option maxRecDepth 22000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2SquareStandard.ARM64 (LocalInvocation CallRun call_length stepCount complete full_run public_trace)

variable {base : Address} {s t : State} {x : Element}

structure Squared (base : Address) (origin current : State) (x : Element) : Prop extends
    LocalState base origin current CallSite.cube.start where
  value : (readFp2 current.mem (xArea origin).base).bytes = x
  valid : BlsG2Neg.ValidCoordinate x
  square : (readFp2 current.mem (zArea origin).base).bytes = squared x

theorem square_step (c : Invocation base) (p : Parsed base c.cpu s x) :
    ∃ ev, LinkedExecution (imageAt base) (entered .square s) ev (complete (entered .square s)) ∧
      CallRun (squareAt base) (entered .square s) ev ∧ Squared base c.cpu (complete (entered .square s)) x := by
  let child := squareInvocation c p
  let entry := entered .square s
  let out := complete entry
  have arg := entered_effect .square base s p.cursor.pc
  have geo := square_geometry p
  obtain ⟨ev, act, ok, observed, frameKept⟩ := full_run child
  have path : LinkedExecution (imageAt base) entry ev out := embed_square act
  have exit : ChildExit .square s out :=
    ⟨ok.returns, ok.stack, ok.live, ok.saved 2, ok.saved 3, ok.saved 4⟩
  have kept (a : Address)
      (away : ¬(zArea c.cpu).Contains a)
      (off : ¬(HMACSHA256.regionSlice (frame c.cpu) 1008 320).Contains a) :
      out.mem.cells a = entry.mem.cells a := by
    apply frameKept
    intro write
    rcases write with dst | spill
    · apply away
      change (BlsFp2Mul.pairRegion (BlsFp2SquareStandard.ARM64.layout entry).output).Contains a at dst
      rw [geo.dest] at dst
      exact dst
    · apply off
      rw [← geo.scratch]
      exact spill
  have post := LocalState.advance c p.toLocalState exit path (fun a away =>
    kept a (fun hit => away (nonsaved c 1520 96 (by decide) hit))
      (fun hit => away (nonsaved c 1008 320 (by decide) hit)))
  have input : readFp2 out.mem (xArea c.cpu).base = readFp2 s.mem (xArea c.cpu).base := by
    apply read_pair_same (local_valid c 1328 96 (by decide))
    intro a h
    have keep := kept a (fun z => local_disjoint c 1328 96 1520 96 (by decide) (by decide) a ⟨h,z⟩)
      (fun nested => local_disjoint c 1008 320 1328 96 (by decide) (by decide) a ⟨nested,h⟩)
    exact keep.trans (congrArg (fun m : Arm64.Memory => m.cells a) arg.memory)
  have arithmetic := ok.value
  change (readFp2 out.mem (BlsFp2SquareStandard.ARM64.layout entry).output).values =
    BlsFp2SquareStandard.ethlibReference
      (readFp2 entry.mem (BlsFp2SquareStandard.ARM64.layout entry).input).bytes at arithmetic
  rw [geo.dest, geo.arg, arg.memory, p.value] at arithmetic
  exact ⟨ev, path, observed, ⟨post, (congrArg BlsFp2Add.Coefficients.bytes input).trans p.value,
    p.valid, bytes_of_values arithmetic⟩⟩

theorem paired_square (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : Parsed base a.cpu s x) (hb : Parsed base b.cpu t x) :
    ∃ sa sb ev, ev.length = 3 + stepCount ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Squared base a.cpu sa x ∧ Squared base b.cpu sb x := by
  have left := (LocalState.call (site := .square) ha.toLocalState).1
  have right := (LocalState.call (site := .square) hb.toLocalState).1
  have da := entered_effect .square base s ha.cursor.pc
  have db := entered_effect .square base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  have publicArgs : BlsFp2SquareStandard.ARM64.SamePublic (entered .square s) (entered .square t) :=
    ⟨da.pc.trans db.pc.symm, da.stack.trans (pos.trans db.stack.symm), da.first.trans (pos.trans db.first.symm),
      da.second.trans ((congrArg (· + 192#64) pos).trans db.second.symm), da.link.trans db.link.symm⟩
  obtain ⟨e, pa, oa, sa⟩ := square_step a ha
  obtain ⟨f, pb, ob, sb⟩ := square_step b hb
  have sameTrace := public_trace (squareInvocation a ha) (squareInvocation b hb) publicArgs oa ob
  rw [← work] at right
  rw [← sameTrace] at pb
  refine ⟨_, _, _, ?_, left.append pa, right.append pb, sa, sb⟩
  rw [List.length_append, invoke_events_length, call_length oa]
  rfl

#print axioms square_step
#print axioms paired_square

end Crypto.BlsG2Uncompress.ARM64
