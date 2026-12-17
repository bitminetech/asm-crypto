import Proofs.BlsG2Uncompress.ARMSignAdmission

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation CPUProjection modeled_abi_of_projection)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp12Mul.ARM64 (view view_mem restore_linked_path)
open Crypto.BlsG2Compress.ARM64 (field_words_view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (inputRegion outputRegion coefficient full_path traces_equal return_status stepBound)

variable {base : Address} {s t : State} {x : Element} {y : Nat × Nat}

structure SignedPoint (base : Address) (origin current : State) (x : Element) (y : Nat × Nat) : Prop extends
    LocalState base origin current 0x1e4 where
  value : (readFp2 current.mem (xArea origin).base).bytes = x
  valid : BlsG2Neg.ValidCoordinate x
  root : (readFp2 current.mem (yArea origin).base).bytes = packed y
  canonicalY : BlsG2Neg.ValidCoordinate (packed y)
  sign : current.mem.read64 (signArea origin).base = BlsFp2SignBit.reference (packed y).c0 (packed y).c1

noncomputable def signChild (c : Invocation base) (p : SignReady base c.cpu s x y) :=
  signInvocation c p.cursor (LocalState.call (site := .sign) p.toLocalState).2
    (by rw [p.root]; exact p.canonicalY)

theorem lift_sign (c : Invocation base) (p : SignReady base c.cpu s x y) {bare : State}
    {ev : List InstructionObservation}
    (run : LinkedExecution (BlsFp2SignBit.ARM64.StandardCall.imageAt (signAt base)) (signChild c p).cpu ev bare)
    (result : BlsFp2SignBit.ARM64.StandardCall.Result (signChild c p) bare) :
    ∃ out, LinkedExecution (imageAt base) (entered .sign s) ev out ∧ SignedPoint base c.cpu out x y := by
  let entry := entered .sign s
  let child := signChild c p
  let sc := BlsFp2SignBit.ARM64.StandardCall.scope (signAt base) entry
  have call := entered_effect .sign base s p.cursor.pc
  have geo := sign_geometry p.cursor
  obtain ⟨out, actual, restored, outside⟩ :=
    restore_linked_path run entry (show child.cpu = view sc entry from rfl)
  have path := embed_sign (base := base) actual
  have before : CPUProjection child.cpu = CPUProjection entry := rfl
  have after : CPUProjection bare = CPUProjection out := by rw [restored]; rfl
  have abi := modeled_abi_of_projection entry child.cpu bare out before after result.abi
  have ret := result.returns
  have live := result.running
  rw [restored] at ret live
  have exit : ChildExit .sign s out :=
    ⟨ret, abi.stack, live, congrFun abi.nonvolatile 1, congrFun abi.nonvolatile 2, congrFun abi.nonvolatile 3⟩
  have kept (a : Address) (off : ¬(signWork c.cpu).Contains a) (away : ¬(signArea c.cpu).Contains a) :
      out.mem.cells a = entry.mem.cells a := by
    apply outside
    rintro (spill | dst)
    · apply off
      rw [← geo.stack]
      exact spill
    · apply away
      rw [← geo.output]
      exact dst
  have post := LocalState.advance c p.toLocalState exit path (fun a away =>
    kept a (fun hit => away (nonsaved c 896 432 (by decide) hit))
      (fun hit => away (nonsaved c 1712 8 (by decide) hit)))
  have pair (i : Nat) (start : 1328 ≤ i) (stop : i + 96 ≤ 1712) :
      let area := Crypto.HMACSHA256.regionSlice (frame c.cpu) i 96
      readFp2 out.mem area.base = readFp2 s.mem area.base := by
    apply read_pair_same (local_valid c i 96 (by omega))
    intro a h
    have keep := kept a (fun nested => local_disjoint c 896 432 i 96 start (by omega) a ⟨nested,h⟩)
      (fun z => local_disjoint c i 96 1712 8 stop (by decide) a ⟨h,z⟩)
    exact keep.trans (congrArg (fun m : Arm64.Memory => m.cells a) call.memory)
  refine ⟨out, path, ⟨post,
    (congrArg BlsFp2Add.Coefficients.bytes (pair 1328 (by decide) (by decide))).trans p.value, p.valid,
    (congrArg BlsFp2Add.Coefficients.bytes (pair 1424 (by decide) (by decide))).trans p.root, p.canonicalY, ?_⟩⟩
  have dst : outputRegion (signChild c p).cpu = signArea c.cpu := geo.output
  have src : inputRegion (signChild c p).cpu = yArea c.cpu := geo.input
  have low : (coefficient (signChild c p).cpu false).base = (yArea c.cpu).base := by
    change (inputRegion (signChild c p).cpu).base + 0#64 = _
    rw [BitVec.add_zero, src]
  have high : (coefficient (signChild c p).cpu true).base = (yArea c.cpu).base + 48#64 := by
    change (inputRegion (signChild c p).cpu).base + 48#64 = _
    rw [src]
  have signed := result.value
  rw [dst, low, high, restored, view_mem, restricted_read64,
    show (signChild c p).cpu = signView base s from rfl, signView, view_mem, field_words_view,
    field_words_view, call.memory] at signed
  rw [← p.root]
  exact signed

theorem paired_sign (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : SignReady base a.cpu s x y) (hb : SignReady base b.cpu t x y) :
    ∃ sa sb ev, ev.length ≤ 3 + stepBound ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      SignedPoint base a.cpu sa x y ∧ SignedPoint base b.cpu sb x y := by
  have ia := (LocalState.call (site := .sign) ha.toLocalState).1
  have ib := (LocalState.call (site := .sign) hb.toLocalState).1
  have da := entered_effect .sign base s ha.cursor.pc
  have db := entered_effect .sign base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  let ca := signChild a ha
  let cb := signChild b hb
  have pub : BlsFp2SignBit.ARM64.StandardCall.SamePublic ca cb := by
    refine ⟨da.stack.trans (pos.trans db.stack.symm), ?_, ?_, da.link.trans db.link.symm⟩
    · exact da.first.trans ((congrArg (· + 96#64) pos).trans db.first.symm)
    · exact da.second.trans ((congrArg (· + 384#64) pos).trans db.second.symm)
  obtain ⟨_, _, _, _, _, _, _, _, pa⟩ := full_path ca
  obtain ⟨_, _, _, _, _, _, _, _, pb⟩ := full_path cb
  have equal := traces_equal pub pa pb
  have nativeB := pb.linked
  rw [← equal] at nativeB
  obtain ⟨u, xa, sa⟩ := lift_sign a ha pa.linked
    (pa.route.result pa.grants pa.original (return_status pa.route.linked pa.grants pa.route.stack) pa.linked)
  obtain ⟨v, xb, sb⟩ := lift_sign b hb nativeB
    (pb.route.result pb.grants pb.original (return_status pb.route.linked pb.grants pb.route.stack) pb.linked)
  rw [← work] at ib
  refine ⟨u, v, _, ?_, ia.append xa, ib.append xb, sa, sb⟩
  rw [List.length_append, invoke_events_length]
  exact Nat.add_le_add_left pa.bounded 3

#print axioms lift_sign
#print axioms paired_sign

end Crypto.BlsG2Uncompress.ARM64
