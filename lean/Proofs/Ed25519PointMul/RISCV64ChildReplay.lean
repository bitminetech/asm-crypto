import Proofs.Ed25519PointMul.RISCV64Children

namespace Crypto.Ed25519.PointMul.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed fields)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register view_pc)
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

def Child.budget : Child → Nat
  | .double => 2332
  | .add => 2798

def Child.compute (ch : Child) (left right : Crypto.Ed25519.PublicKey.ExtendedPoint) :
    Crypto.Ed25519.PublicKey.ExtendedPoint :=
  match ch with
  | .double => Crypto.Ed25519.PublicKey.double left
  | .add => Crypto.Ed25519.PublicKey.add left right

structure ChildResult {base : Addr} (c : Call base) (ch : Child) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 ch.continuation
  stack : t.reg 2#5 = (frameRegion c.cpu).base
  status : t.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r
  valid : WellFormed (pointAt t (ch.output c.cpu).base)
  coordinates : (fields (pointAt t (ch.output c.cpu).base)).point =
    ch.compute (fields (pointAt s (ch.input c.cpu).base)).point
      (fields (pointAt s (snapshotRegion c.cpu).base)).point
  frame : ∀ p, ¬(ch.scratch c.cpu).Contains p → ¬(ch.output c.cpu).Contains p → t.mem.cells p = s.mem.cells p

theorem transportDouble {base : Addr} (c : Call base) {s u : CPU} {past : List (List Access)}
    (d : Dispatch c .double s u) (path : Trace base c.cpu c.start past u)
    (valid : WellFormed (pointAt u (Child.input .double c.cpu).base))
    {t : CPU} {events : List (List Access)}
    (run : BorrowedSailTrace (PointDouble.RISCV64.borrow (doubleBase base)
      (doubleCall c d path valid).toInvocation.cpu).protected
        (doubleCall c d path valid).toInvocation.cpu events t)
    (result : PointDouble.RISCV64.SerialResult (doubleCall c d path valid).toInvocation t) :
    ∃ out, Trace base c.cpu u events out ∧ ChildResult c .double u out := by
  let child := doubleCall c d path valid
  obtain ⟨out, restored, viewed, frame⟩ := child.restore run
  have keep (r : Reg) : out.reg r = t.reg r := by rw [viewed, view_register]
  have pc : out.pc = t.pc := by rw [viewed, view_pc]
  have inputAt : PointDouble.RISCV64.input child.toInvocation.cpu =
      pointAt u (Child.input .double c.cpu).base := by
    unfold PointDouble.RISCV64.input
    change pointAt child.toInvocation.cpu (PointDouble.RISCV64.inputRegion u).base = _
    rw [child.internal_view, pointAt_view]
    rw [doubleInput d]
    rfl
  have outputAt : PointDouble.RISCV64.output child.toInvocation.cpu t =
      pointAt out (Child.output .double c.cpu).base := by
    unfold PointDouble.RISCV64.output
    change pointAt t (PointDouble.RISCV64.outputRegion u).base = _
    rw [viewed, pointAt_view, doubleOutput d]
  have pathOut : Trace base c.cpu u events out := widen restored (doubleContained d)
  have eq := result.coordinates
  change (fields (PointDouble.RISCV64.output child.toInvocation.cpu t)).point =
    Crypto.Ed25519.PublicKey.double (fields (PointDouble.RISCV64.input child.toInvocation.cpu)).point at eq
  rw [outputAt, inputAt] at eq
  have realValid : WellFormed (pointAt out (Child.output .double c.cpu).base) := by
    rw [← outputAt]
    exact result.valid
  refine ⟨out, pathOut, ⟨pc.trans (result.link.trans d.link), (keep _).trans (result.stack.trans d.stack),
    (keep _).trans result.status, fun i => (keep _).trans (result.saved i),
    fun r h => (keep _).trans (result.platform r h), realValid, eq, ?_⟩⟩
  intro p scratch output
  apply frame
  intro written
  rcases written with hit | hit
  · exact scratch (doubleScratch d ▸ hit)
  · exact output (doubleOutput d ▸ hit)

theorem doubleReplay {base : Addr} (c : Call base) {s u : CPU} {past : List (List Access)}
    (d : Dispatch c .double s u) (path : Trace base c.cpu c.start past u)
    (valid : WellFormed (pointAt u (Child.input .double c.cpu).base)) :
    ∃ out events, Trace base c.cpu u events out ∧ ChildResult c .double u out ∧ events.length ≤ Child.budget .double := by
  let child := doubleCall c d path valid
  obtain ⟨t, events, run, cost, result⟩ := PointDouble.RISCV64.serial_doubling child.toInvocation
  obtain ⟨out, lifted, summary⟩ := transportDouble c d path valid run result
  exact ⟨out, events, lifted, summary, cost⟩

#print axioms doubleReplay

theorem transportAdd {base : Addr} (c : Call base) {s u : CPU} {past : List (List Access)}
    (d : Dispatch c .add s u) (path : Trace base c.cpu c.start past u)
    (valid : WellFormed (pointAt u (Child.input .add c.cpu).base))
    (right : WellFormed (pointAt u (snapshotRegion c.cpu).base))
    {t : CPU} {events : List (List Access)}
    (run : BorrowedSailTrace (PointAdd.RISCV64.borrow (addBase base)
      (addCall c d path valid right).toInvocation.cpu).protected
        (addCall c d path valid right).toInvocation.cpu events t)
    (result : PointAdd.RISCV64.SerialResult (addCall c d path valid right).toInvocation t) :
    ∃ out, Trace base c.cpu u events out ∧ ChildResult c .add u out := by
  let child := addCall c d path valid right
  obtain ⟨out, restored, viewed, frame⟩ := child.restore run
  have keep (r : Reg) : out.reg r = t.reg r := by rw [viewed, view_register]
  have pc : out.pc = t.pc := by rw [viewed, view_pc]
  have inputAt : PointAdd.RISCV64.input child.toInvocation.cpu =
      pointAt u (Child.input .add c.cpu).base := by
    unfold PointAdd.RISCV64.input
    change pointAt child.toInvocation.cpu (PointAdd.RISCV64.inputRegion u).base = _
    rw [child.internal_view, pointAt_view]
    rw [addInput d]
    rfl
  have outputAt : PointAdd.RISCV64.output child.toInvocation.cpu t =
      pointAt out (Child.output .add c.cpu).base := by
    unfold PointAdd.RISCV64.output
    change pointAt t (PointAdd.RISCV64.outputRegion u).base = _
    rw [viewed, pointAt_view, addOutput d]

  have rightAt : PointAdd.RISCV64.rightInput child.toInvocation.cpu =
      pointAt u (snapshotRegion c.cpu).base := by
    unfold PointAdd.RISCV64.rightInput
    change pointAt child.toInvocation.cpu (PointAdd.RISCV64.rightRegion u).base = _
    rw [child.internal_view, pointAt_view, addRight d]
    rfl
  have pathOut : Trace base c.cpu u events out := widen restored (addContained d)
  have eq := result.coordinates
  change (fields (PointAdd.RISCV64.output child.toInvocation.cpu t)).point =
    Crypto.Ed25519.PublicKey.add (fields (PointAdd.RISCV64.input child.toInvocation.cpu)).point (fields (PointAdd.RISCV64.rightInput child.toInvocation.cpu)).point at eq
  rw [outputAt, inputAt, rightAt] at eq
  have realValid : WellFormed (pointAt out (Child.output .add c.cpu).base) := by
    rw [← outputAt]
    exact result.valid
  refine ⟨out, pathOut, ⟨pc.trans (result.link.trans d.link), (keep _).trans (result.stack.trans d.stack),
    (keep _).trans result.status, fun i => (keep _).trans (result.saved i),
    fun r h => (keep _).trans (result.platform r h), realValid, eq, ?_⟩⟩
  intro p scratch output
  apply frame
  intro written
  rcases written with hit | hit
  · exact scratch (addScratch d ▸ hit)
  · exact output (addOutput d ▸ hit)

theorem addReplay {base : Addr} (c : Call base) {s u : CPU} {past : List (List Access)}
    (d : Dispatch c .add s u) (path : Trace base c.cpu c.start past u)
    (valid : WellFormed (pointAt u (Child.input .add c.cpu).base))
    (right : WellFormed (pointAt u (snapshotRegion c.cpu).base)) :
    ∃ out events, Trace base c.cpu u events out ∧ ChildResult c .add u out ∧ events.length ≤ Child.budget .add := by
  let child := addCall c d path valid right
  obtain ⟨t, events, run, cost, result⟩ := PointAdd.RISCV64.serial_addition child.toInvocation
  obtain ⟨out, lifted, summary⟩ := transportAdd c d path valid right run result
  exact ⟨out, events, lifted, summary, cost⟩

#print axioms addReplay

end Crypto.Ed25519.PointMul.RISCV64
