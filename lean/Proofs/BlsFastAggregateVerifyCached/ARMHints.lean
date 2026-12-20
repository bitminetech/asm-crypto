import Proofs.BlsFastAggregateVerifyCached.ARMAheadReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Crypto.BlsFastAggregateVerifyCached.Image
open Arm64 (State Instr)
open Crypto.ARM64.Imported (address_delta loaded_fetch_of_fetch instructionObservation)
open Crypto.ARM64.Linked (PureOperation LinkedExecution)
open Crypto.Baseline (Address)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

def hint (off : Address) : Instr := .prfm 0 (.Offset .x13 off)

theorem hint_pure (off : Address) : PureOperation (hint off) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def hintSite (atPC : Nat) (off : Address) :=
  ((program 0).readWordOff atPC).bind Arm64.decode = some (hint off)

theorem hint_sites :
    hintSite 228 0 ∧ hintSite 232 40 ∧ hintSite 252 0 ∧
    hintSite 256 64 ∧ hintSite 260 128 ∧ hintSite 264 144 := by
  unfold hintSite
  decide +kernel

theorem hint_linked {base : Address} {atPC : Nat} {off : Address} (s : State)
    (site : hintSite atPC off) (lt : atPC < 2^64) (pc : s.pc = base + BitVec.ofNat 64 atPC)
    (live : s.status = .Running) (im : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩] s.advancePC := by
  have fetched : (imageAt base .wrapper).fetch s.pc = some (hint off) := by
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [pc,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
    exact site
  exact .step (routine := Image.wrapper) (.pure (hint_pure off)) live fetched
    (loaded_fetch_of_fetch im fetched) (.nil _ live)

def hintKey : List Instr :=
  [.ldr .W64 .X64 false .x12 (.Offset .x21 8),.dataProc3 .W64 .MADD .x13 .x11 .x12 .x19]

def hintSlot : List Instr :=
  [.ldr .W64 .X64 false .x12 (.Offset .x21 16),.addSubShift .W64 .ADD .x12 .x21 .x12 .LSL 0,
   .moveWide .W64 .MOVZ .x13 152 0,.dataProc3 .W64 .MADD .x13 .x11 .x13 .x12]

theorem key_checked : checkStraightLine (routineImage arm64Instructions) 220 hintKey = true := by
  decide +kernel

theorem slot_checked : checkStraightLine (routineImage arm64Instructions) 236 hintSlot = true := by
  decide +kernel

#print axioms hint_pure
#print axioms hint_sites
#print axioms hint_linked
#print axioms key_checked
#print axioms slot_checked

end Crypto.BlsFastAggregateVerifyCached.ARM64
