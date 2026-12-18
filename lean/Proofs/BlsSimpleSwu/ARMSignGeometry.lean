import Proofs.BlsSimpleSwu.ARMWrite

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsFp2Sgn0.ARM64 (inputRegion outputRegion stackRegion)
open Crypto.BlsFp6Mul (reduced)

def signSite (y : Bool) : CallSite := if y then .signY else .signU
def signSource (y : Bool) : Operand := if y then .work 6 else .input
def signOffset (y : Bool) : Nat := if y then 872 else 864
def signArea (origin : State) (y : Bool) : Region := scratch origin (signOffset y) 8

structure SignReady (base : Address) (origin current : State) (y : Bool) : Prop extends
    LocalState base origin current (signSite y).start where
  canonical : reduced (read (layout base origin) current.mem (signSource y))

structure SignGeometry (base : Address) (origin e : State) (y : Bool) : Prop where
  src : inputRegion e = (signSource y).region (layout base origin)
  dst : outputRegion e = signArea origin y
  child : stackRegion e = childArea origin 320

variable {base : Address} {origin s : State} {y : Bool}

theorem sign_geometry (p : SignReady base origin s y) :
    SignGeometry base origin (entered (signSite y) s) y := by
  let e := entered (signSite y) s
  have call := entered_effect (signSite y) base s p.cursor.pc
  constructor
  · change Region.mk (e.readReg64 .x0) 96 = _
    rw [call.first]
    cases y <;> simp [signSite,signSource,CallSite.first,p.cursor.stack,p.cursor.inputPointer,
      Operand.region,layout,Layout.workArea,Layout.inputArea,regionSlice]
  · change Region.mk (e.readReg64 .x1) 8 = Region.mk (scratch origin (signOffset y) 8).base 8
    rw [call.second,scratch_base]
    cases y <;> simp [signSite,CallSite.second,p.cursor.stack,signOffset]
  · change Region.mk (e.sp - 320#64) 320 = _
    rw [call.stack,p.cursor.stack,← child_base origin _ (by decide : 320 ≤ 1456)]
    rfl

theorem sign_bound (y : Bool) : 1456 + signOffset y + 8 ≤ 2336 := by cases y <;> decide

theorem sign_valid (c : Invocation base) (y : Bool) : (signArea c.cpu y).Valid :=
  local_valid c _ _ ((sign_bound y).trans (by decide))

theorem sign_slot (base : Address) (origin : State) (i : Fin 9) :
    (Operand.work i).region (layout base origin) = scratch origin (96 * i.val) 96 := by
  change Region.mk (workingStack origin + BitVec.ofNat 64 (96 * i.val)) 96 =
    Region.mk (scratch origin (96 * i.val) 96).base 96
  rw [scratch_base]

theorem slot_bit_disjoint (c : Invocation base) (i : Fin 9) (y : Bool) :
    ((Operand.work i).region (layout base c.cpu)).Disjoint (signArea c.cpu y) := by
  rw [sign_slot]
  exact local_disjoint c _ _ _ _ (by cases y <;> unfold signOffset <;> simp <;> omega)
    ((sign_bound y).trans (by decide))

theorem sign_separated (c : Invocation base) (p : SignReady base c.cpu s y) :
    let e := entered (signSite y) s
    ∀ a, (BlsFp2Sgn0.ARM64.scope (signAt base) e).exclusive a →
      (BlsFp2Sgn0.ARM64.scope (signAt base) e).shared a → False := by
  intro e a held shared
  have geo := sign_geometry p
  have inside : (frame c.cpu).Contains a := by
    rcases held with child | bit
    · rw [geo.child] at child
      exact local_inside c 1136 320 (by decide) child
    · rw [geo.dst] at bit
      exact local_inside c _ _ ((sign_bound y).trans (by decide)) bit
  rcases shared with wrapper | canonical | multiply | pool | src
  · exact c.separated a (.inr inside) (.inr (.inl ⟨.sign .wrapper,wrapper⟩))
  · exact c.separated a (.inr inside) (.inr (.inl ⟨.sign (.canonical .canonical),canonical⟩))
  · exact c.separated a (.inr inside) (.inr (.inl ⟨.sign (.canonical .multiply),multiply⟩))
  · exact c.separated a (.inr inside) (.inr (.inr ⟨.signModulus,pool⟩))
  · rw [geo.src] at src
    rcases held with child | bit
    · rw [geo.child] at child
      exact Operand.apart (layout_valid c) (signSource y) a ⟨child_inside c 320 (by decide) child,src⟩
    · rw [geo.dst] at bit
      cases y
      · exact c.separated a (.inr inside) (.inl src)
      · exact slot_bit_disjoint c 6 true a ⟨src,bit⟩

#print axioms sign_geometry
#print axioms sign_bound
#print axioms sign_valid
#print axioms sign_slot
#print axioms slot_bit_disjoint
#print axioms sign_separated

end Crypto.BlsSimpleSwu.ARM64
