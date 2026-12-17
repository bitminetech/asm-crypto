import Proofs.BlsG2Uncompress.ARMCubeAdmission
import Proofs.ARM64.ImportedScheduledGuarantees

set_option maxRecDepth 26000
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation runDecoded CPUProjection modeled_abi_of_projection)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul.ARM64 (packed_words packed_coefficients)
open Crypto.BlsFp12Mul.ARM64 (view view_mem readWords_view restore_linked_path)
open Crypto.BlsFp2MulStandard.ARM64 (clipped full_serial path_of_running linked allowedCode public_trace)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open EthLib.Base.ByteOrder (toLE_ofLE)
open Crypto.BlsFpNeg (ofLE_words)

variable {base : Address} {s t : State} {x : Element}

structure Cubed (base : Address) (origin current : State) (x : Element) : Prop extends
    LocalState base origin current CallSite.add.start where
  value : (readFp2 current.mem (xArea origin).base).bytes = x
  valid : BlsG2Neg.ValidCoordinate x
  cube : (readFp2 current.mem (rhsArea origin).base).bytes = cubed x

theorem encoded_pair (m : Arm64.Memory) (a : Address) :
    BlsFp2MulStandard.ARM64.encoded m a = (readFp2 m a).bytes := by
  simp only [BlsFp2MulStandard.ARM64.encoded, BlsFp2MulStandard.ARM64.encodeCoefficient,
    packed_words, ← ofLE_words, toLE_ofLE]
  rfl

theorem cube_step (c : Invocation base) (p : Squared base c.cpu s x) :
    let child := clipped (cubeInvocation c p)
    ∃ out events, LinkedExecution (imageAt base) (entered .cube s) events out ∧
      Replay (imageAt base .multiply) child.cpu BlsFp2MulStandard.ARM64.code events
        (runDecoded BlsFp2MulStandard.ARM64.code child.cpu) ∧ Cubed base c.cpu out x := by
  intro child
  let e := entered .cube s
  let childScope := BlsFp2MulStandard.ARM64.scope (mulAt base) e
  have arg := entered_effect .cube base s p.cursor.pc
  have geo := cube_geometry p
  have facts := full_serial child
  obtain ⟨events, walk⟩ := path_of_running child.pc child.codeLoaded facts.running
  obtain ⟨out, actual, restored, untouched⟩ :=
    restore_linked_path (linked walk allowedCode) e (show child.cpu = view childScope e from rfl)
  have path := embed_mul actual
  have before : CPUProjection child.cpu = CPUProjection e := rfl
  have after : CPUProjection (runDecoded BlsFp2MulStandard.ARM64.code child.cpu) =
      CPUProjection out := by rw [restored]; rfl
  have abi := modeled_abi_of_projection e child.cpu _ out before after facts.abi
  have returns := facts.returns
  have running := facts.running
  rw [restored] at returns running
  have exit : ChildExit .cube s out :=
    ⟨returns, abi.stack, running, congrFun abi.nonvolatile 1, congrFun abi.nonvolatile 2,
      congrFun abi.nonvolatile 3⟩
  have kept (a : Address) (away : ¬(rhsArea c.cpu).Contains a)
      (off : ¬(HMACSHA256.regionSlice (frame c.cpu) 944 384).Contains a) :
      out.mem.cells a = e.mem.cells a := by
    apply untouched
    rintro (dst | spill)
    · apply away
      rw [← geo.dst]
      exact dst
    · apply off
      rw [← geo.scratch]
      exact spill
  have post := LocalState.advance c p.toLocalState exit path (fun a away =>
    kept a (fun hit => away (nonsaved c 1616 96 (by decide) hit))
      (fun hit => away (nonsaved c 944 384 (by decide) hit)))
  have input : readFp2 out.mem (xArea c.cpu).base = readFp2 s.mem (xArea c.cpu).base := by
    apply read_pair_same (local_valid c 1328 96 (by decide))
    intro a h
    have keep := kept a (fun z => local_disjoint c 1328 96 1616 96 (by decide) (by decide) a ⟨h,z⟩)
      (fun nested => local_disjoint c 944 384 1328 96 (by decide) (by decide) a ⟨nested,h⟩)
    exact keep.trans (congrArg (fun m : Arm64.Memory => m.cells a) arg.memory)
  have numeric := facts.answer
  rw [restored] at numeric
  change BlsFp2Mul.ARM64.values (view childScope out).mem (BlsFp2MulStandard.ARM64.result e).base =
    BlsFp2MulStandard.ethlibReference
      (BlsFp2MulStandard.ARM64.encoded (view childScope e).mem (BlsFp2MulStandard.ARM64.left e).base)
      (BlsFp2MulStandard.ARM64.encoded (view childScope e).mem (BlsFp2MulStandard.ARM64.right e).base) at numeric
  rw [geo.a, geo.b, geo.dst] at numeric
  simp only [BlsFp2Mul.ARM64.values, BlsFp2MulStandard.ARM64.encoded, BlsFp2MulStandard.ARM64.encodeCoefficient,
    view_mem, readWords_view] at numeric
  change BlsFp2Mul.ARM64.values out.mem (rhsArea c.cpu).base = BlsFp2MulStandard.ethlibReference
    (BlsFp2MulStandard.ARM64.encoded e.mem (zArea c.cpu).base)
    (BlsFp2MulStandard.ARM64.encoded e.mem (xArea c.cpu).base) at numeric
  rw [packed_coefficients, encoded_pair, encoded_pair, arg.memory, p.square, p.value] at numeric
  exact ⟨out, events, path, walk, ⟨post, (congrArg BlsFp2Add.Coefficients.bytes input).trans p.value,
    p.valid, bytes_of_values numeric⟩⟩

theorem paired_cube (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : Squared base a.cpu s x) (hb : Squared base b.cpu t x) :
    ∃ sa sb ev, ev.length = 4 + BlsFp2MulStandard.ARM64.code.length ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Cubed base a.cpu sa x ∧ Cubed base b.cpu sb x := by
  have left := (LocalState.call (site := .cube) ha.toLocalState).1
  have right := (LocalState.call (site := .cube) hb.toLocalState).1
  have da := entered_effect .cube base s ha.cursor.pc
  have db := entered_effect .cube base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  have publicArgs : PublicRegisters BlsFp2Mul.ARM64.publicEntry (entered .cube s) (entered .cube t) := by
    refine ⟨da.pc.trans db.pc.symm, da.stack.trans (pos.trans db.stack.symm), ?_⟩
    intro r member
    simp only [BlsFp2Mul.ARM64.publicEntry, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact da.first.trans ((congrArg (· + 192#64) pos).trans db.first.symm)
    · exact da.second.trans (pos.trans db.second.symm)
    · exact da.third.trans ((congrArg (· + 288#64) pos).trans db.third.symm)
    · exact da.link.trans db.link.symm
  obtain ⟨u, e, pa, oa, sa⟩ := cube_step a ha
  obtain ⟨v, f, pb, ob, sb⟩ := cube_step b hb
  have pub : PublicRegisters BlsFp2Mul.ARM64.publicEntry
      (clipped (cubeInvocation a ha)).cpu (clipped (cubeInvocation b hb)).cpu :=
    ⟨publicArgs.pc, publicArgs.stack, fun i h => publicArgs.values i h⟩
  have sameTrace := public_trace (base := mulAt base) oa ob pub
  rw [← work] at right
  rw [← sameTrace] at pb
  refine ⟨u, v, _, ?_, left.append pa, right.append pb, sa, sb⟩
  rw [List.length_append, invoke_events_length, oa.event_count]
  rfl

#print axioms encoded_pair
#print axioms cube_step
#print axioms paired_cube

end Crypto.BlsG2Uncompress.ARM64
