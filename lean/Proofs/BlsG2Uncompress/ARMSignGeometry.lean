import Proofs.BlsG2Uncompress.ARMThroughRoot
import Proofs.BlsFp2SignBit.ARMStandardTrace

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (inputRegion outputRegion stackRegion)

variable {base : Address} {s : State} {x : Element} {y : Nat × Nat}

theorem packed_root_valid {a : Element} (ok : BlsFp2Sqrt.reference a = some y) :
    BlsG2Neg.ValidCoordinate (packed y) := by
  unfold BlsFp2Sqrt.reference at ok
  obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [packed_eq]
  exact coordinate_valid r

structure SignReady (base : Address) (origin current : State) (x : Element) (y : Nat × Nat) : Prop extends
    LocalState base origin current CallSite.sign.start where
  value : (readFp2 current.mem (xArea origin).base).bytes = x
  valid : BlsG2Neg.ValidCoordinate x
  root : (readFp2 current.mem (yArea origin).base).bytes = packed y
  canonicalY : BlsG2Neg.ValidCoordinate (packed y)

theorem accept_root {origin : State} (p : Rooted base origin s x)
    (ok : BlsFp2Sqrt.reference (rhs x) = some y) :
    ∃ out, LinkedExecution (imageAt base) s [statusObservation .sqrt base (workingStack origin) 0#64] out ∧
      SignReady base origin out x y := by
  have status : s.readReg64 .x0 = 0#64 := by rw [p.status, ok]; rfl
  obtain ⟨test, cursor, keep⟩ := test_status .sqrt p.cursor p.context
  have ctx := p.context.advance test
    (fun a _ => congrArg (fun m : Arm64.Memory => m.cells a) keep)
    (fun a _ => congrArg (fun m : Arm64.Memory => m.cells a) keep)
  rw [status_observation .sqrt p.cursor p.context, status] at test
  rw [status] at cursor
  refine ⟨_, test, ⟨⟨cursor, ctx, ?_, ?_⟩, ?_, p.valid, ?_, packed_root_valid ok⟩⟩
  · rw [keep]; exact p.saved
  · rw [keep]; exact p.frame
  · rw [keep]; exact p.value
  · rw [keep]; exact p.root y ok

def signWork (origin : State) := regionSlice (frame origin) 896 432

structure SignGeometry (origin e : State) : Prop where
  input : inputRegion e = yArea origin
  output : outputRegion e = signArea origin
  stack : stackRegion e = signWork origin

theorem sign_geometry {origin : State} (cur : Cursor base origin s CallSite.sign.start) :
    SignGeometry origin (entered .sign s) := by
  have call := entered_effect .sign base s cur.pc
  constructor
  · change (⟨(entered .sign s).readReg64 .x0, 96⟩ : Region) = ⟨(yArea origin).base, 96⟩
    rw [call.first, y_base, ← cur.stack]; rfl
  · change (⟨(entered .sign s).readReg64 .x1, 8⟩ : Region) = ⟨(signArea origin).base, 8⟩
    rw [call.second, sign_base, ← cur.stack]; rfl
  · rw [stackRegion, call.stack, cur.stack, workingStack, BitVec.sub_sub, signWork, frame,
      stackRegion_slice _ _ _ _ (by decide)]
    rfl

theorem sign_separated (c : Invocation base) {e : State} (geo : SignGeometry c.cpu e)
    (a : Address) (write : (BlsFp2SignBit.ARM64.StandardCall.scope (signAt base) e).exclusive a)
    (read : (BlsFp2SignBit.ARM64.StandardCall.scope (signAt base) e).shared a) : False := by
  change (stackRegion e).Contains a ∨ (outputRegion e).Contains a at write
  rw [geo.stack, geo.output] at write
  have inFrame : (frame c.cpu).Contains a :=
    write.elim (local_inside c 896 432 (by decide)) (local_inside c 1712 8 (by decide))
  rcases read with wrapper | sign | canonical | multiply | pool | input | child
  · exact c.separated a (.inr inFrame) (.inr (.inl ⟨.sign .wrapper, wrapper⟩))
  · exact c.separated a (.inr inFrame) (.inr (.inl ⟨.sign (.sign .wrapper), sign⟩))
  · exact c.separated a (.inr inFrame) (.inr (.inl ⟨.sign (.sign .canonical), canonical⟩))
  · exact c.separated a (.inr inFrame) (.inr (.inl ⟨.sign (.sign .multiply), multiply⟩))
  · exact c.separated a (.inr inFrame) (.inr (.inr ⟨.signModulus, pool⟩))
  · change (inputRegion e).Contains a at input
    rw [geo.input] at input
    exact write.elim
      (fun h => local_disjoint c 896 432 1424 96 (by decide) (by decide) a ⟨h, input⟩)
      (fun h => local_disjoint c 1424 96 1712 8 (by decide) (by decide) a ⟨input, h⟩)
  · exact c.separated a (.inr inFrame) (.inr (.inr ⟨.signChildModulus, child⟩))

#print axioms packed_root_valid
#print axioms accept_root
#print axioms sign_geometry
#print axioms sign_separated

end Crypto.BlsG2Uncompress.ARM64
