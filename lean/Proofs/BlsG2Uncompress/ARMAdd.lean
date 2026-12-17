import Proofs.BlsG2Uncompress.ARMAddAdmission

set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.BlsFp2AddStandard.ARM64 (Routes left right dst memInput values run result_state
  output_word outside_result preserved paired_trace publicEntry stepCount)

variable {base : Address} {s t : State} {x : Element}

structure RhsReady (base : Address) (origin current : State) (x : Element) : Prop extends
    LocalState base origin current CallSite.sqrt.start where
  value : (readFp2 current.mem (xArea origin).base).bytes = x
  valid : BlsG2Neg.ValidCoordinate x
  radicand : (readFp2 current.mem (zArea origin).base).bytes = rhs x

theorem add_value {location : Address} (child : BlsFp2AddStandard.ARM64.Call location)
    (r : Routes child) :
    (readFp2 (BlsFp2AddStandard.ARM64.finish location child.cpu).mem (dst child.cpu).base).values =
      BlsFp2AddStandard.ethlibReference (readFp2 child.cpu.mem (left child.cpu).base).bytes
        (readFp2 child.cpu.mem (right child.cpu).base).bytes := by
  have numeric : values (BlsFp2AddStandard.ARM64.finish location child.cpu).mem (dst child.cpu) =
      BlsFp2AddStandard.ethlibReference (memInput left child.cpu) (memInput right child.cpu) := by
    unfold values memInput
    rw [output_word child r.lowReady r.highReady false, output_word child r.lowReady r.highReady true]
    exact Prod.ext
      (BlsFpAdd.residues_ethlib _ _ (child.canonicalLeft false) (child.canonicalRight false))
      (BlsFpAdd.residues_ethlib _ _ (child.canonicalLeft true) (child.canonicalRight true))
  simp only [values, memInput, (add_lanes _).1, (add_lanes _).2] at numeric
  exact numeric

theorem add_step (c : Invocation base) (p : Cubed base c.cpu s x) :
    let out := BlsFp2AddStandard.ARM64.finish (addAt base) (entered .add s)
    ∃ r : Routes (addInvocation c p), LinkedExecution (imageAt base) (entered .add s) r.observations out ∧
      RhsReady base c.cpu out x := by
  intro out
  let child := addInvocation c p
  let e := entered .add s
  have arg := entered_effect .add base s p.cursor.pc
  have geo := add_geometry p
  obtain ⟨r, act⟩ := run child
  have path : LinkedExecution (imageAt base) e r.observations out := embed_add act
  obtain ⟨live, ret, sp, _⟩ := result_state child r.lowReady r.highReady
  have regs := preserved child r.lowReady r.highReady
  have exit : ChildExit .add s out :=
    ⟨ret, sp, live, regs.regs 19#5 (by decide), regs.regs 20#5 (by decide), regs.regs 21#5 (by decide)⟩
  have kept (a : Address) (away : ¬(zArea c.cpu).Contains a)
      (off : ¬(HMACSHA256.regionSlice (frame c.cpu) 1280 48).Contains a) :
      out.mem.cells a = e.mem.cells a := by
    apply outside_result child r.lowReady r.highReady a
    · rw [← geo.out] at away
      exact away
    · rw [← geo.scratch] at off
      exact off
  have post := LocalState.advance c p.toLocalState exit path (fun a away =>
    kept a (fun hit => away (nonsaved c 1520 96 (by decide) hit))
      (fun hit => away (nonsaved c 1280 48 (by decide) hit)))
  have input : readFp2 out.mem (xArea c.cpu).base = readFp2 s.mem (xArea c.cpu).base := by
    apply read_pair_same (local_valid c 1328 96 (by decide))
    intro a h
    have keep := kept a (fun z => local_disjoint c 1328 96 1520 96 (by decide) (by decide) a ⟨h,z⟩)
      (fun nested => local_disjoint c 1280 48 1328 96 (by decide) (by decide) a ⟨nested,h⟩)
    exact keep.trans (congrArg (fun m : Arm64.Memory => m.cells a) arg.memory)
  have numeric := add_value child r
  change (readFp2 out.mem (dst e).base).values =
    BlsFp2AddStandard.ethlibReference (readFp2 e.mem (left e).base).bytes (readFp2 e.mem (right e).base).bytes at numeric
  rw [geo.out, geo.a, geo.b, arg.memory, p.cube, twist_at c p.context] at numeric
  exact ⟨r, path, ⟨post, (congrArg BlsFp2Add.Coefficients.bytes input).trans p.value, p.valid, bytes_of_values numeric⟩⟩

theorem paired_add (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : Cubed base a.cpu s x) (hb : Cubed base b.cpu t x) :
    ∃ sa sb ev, ev.length = 5 + stepCount ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      RhsReady base a.cpu sa x ∧ RhsReady base b.cpu sb x := by
  have ia := (LocalState.call (site := .add) ha.toLocalState).1
  have ib := (LocalState.call (site := .add) hb.toLocalState).1
  have da := entered_effect .add base s ha.cursor.pc
  have db := entered_effect .add base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  have publicArgs : PublicRegisters publicEntry (entered .add s) (entered .add t) := by
    refine ⟨da.pc.trans db.pc.symm, da.stack.trans (pos.trans db.stack.symm), ?_⟩
    intro r member
    simp only [publicEntry, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact da.first.trans ((congrArg (· + 288#64) pos).trans db.first.symm)
    · exact da.second.trans ((congrArg (· + BitVec.ofNat 64 (arm64TwistDelta - 0x1b4))
        (ha.cursor.pc.trans hb.cursor.pc.symm)).trans db.second.symm)
    · exact da.third.trans ((congrArg (· + 192#64) pos).trans db.third.symm)
    · exact da.link.trans db.link.symm
  obtain ⟨ra, pa, sa⟩ := add_step a ha
  obtain ⟨rb, pb, sb⟩ := add_step b hb
  have sameTrace := paired_trace ra rb publicArgs
  rw [← work] at ib
  rw [← sameTrace] at pb
  refine ⟨_, _, _, ?_, ia.append pa, ib.append pb, sa, sb⟩
  rw [List.length_append, invoke_events_length, ra.count]
  rfl

#print axioms add_value
#print axioms add_step
#print axioms paired_add

end Crypto.BlsG2Uncompress.ARM64
