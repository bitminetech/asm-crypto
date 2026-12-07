import Proofs.SHA512Blocks.RISCV64OrdinaryExtraClear

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.SHA512OneShot.RISCV64 (clearSecondBlock)

set_option maxRecDepth 8192 in
theorem extraBorrowKeepsByte {core back : CPU} (call : Subcall core 1#64)
    (same : back = returned core 1) (p : Addr) (stack : outsideFrame core p)
    (state : 64 ≤ (p - core.reg 10#5).toNat) :
    back.mem.cells p = core.mem.cells p := by
  have subcall : (returned core 1).mem.cells p = core.mem.cells p :=
    Eq.mp (congrArg (fun n : Nat => (returned core n).mem.cells p = core.mem.cells p)
      (show (1#64).toNat = 1 from rfl)) (subcallKeepsOutside call p stack state)
  exact (congrArg (fun u : CPU => u.mem.cells p) same).trans subcall

private abbrev lengthCountAddress {base : Addr} (c : Invocation base) :=
  c.view.reg 2#5 - 320#64 + 64#64

private theorem preservedCountWord {core previous : Arm64.Memory} (p : Addr)
    (keep : ∀ j : Fin 8, core.cells (p + BitVec.ofNat 64 j.val) =
      previous.cells (p + BitVec.ofNat 64 j.val)) :
    core.read64 p = previous.read64 p :=
  read64_eq_of_cells p keep

private theorem countStoredElsewhere (old core before : Arm64.Memory) (p slot n : Addr)
    (write : core = old.write64 slot n) (same : old = before)
    (outside : ∀ j : Fin 8, 8 ≤ (p + BitVec.ofNat 64 j.val - slot).toNat) :
    core.read64 p = before.read64 p := by
  apply preservedCountWord
  intro j
  let b := p + BitVec.ofNat 64 j.val
  exact (congrArg (fun m : Arm64.Memory => m.cells b) write).trans
    ((preservesOtherWord old slot n b (outside j)).trans (congrArg (fun m : Arm64.Memory => m.cells b) same))

set_option maxRecDepth 16384 in
private theorem extraSetupCountPreserved {base : Addr} (c : Invocation base) :
    let s := chosenState c
    let p := lengthCountAddress c
    (extraEntry s).mem.read64 p = s.mem.read64 p := by
  let s := chosenState c
  let ready := extraBuffers s
  let core := extraEntry s
  let p := lengthCountAddress c
  have prepare := passBuffers_effect s
  have readySP : ready.reg 2#5 = c.view.reg 2#5 - 432#64 := prepare.2.1.trans (ordinarySelectedView c).stack
  have wrote : core.mem = ready.mem.write64 (ready.reg 2#5 + 104#64) (ready.reg 12#5) :=
    (extraDispatch_effect ready).2.2.2.2.2.2
  have pureMem : ready.mem = s.mem := prepare.2.2.2.2.2
  have gaps (j : Fin 8) : 8 ≤ (p + BitVec.ofNat 64 j.val - (ready.reg 2#5 + 104#64)).toNat := by
    rw [readySP]
    exact (updateCountGaps (c.view.reg 2#5) j).1
  exact countStoredElsewhere ready.mem core.mem s.mem p (ready.reg 2#5 + 104#64) (ready.reg 12#5) wrote pureMem gaps

private theorem extraCallCountPreserved (core back : CPU) (sub : Subcall core 1#64)
    (returnedState : back = returned core 1) (p : Addr)
    (frame : ∀ j : Fin 8, outsideFrame core (p + BitVec.ofNat 64 j.val))
    (hash : ∀ j : Fin 8, 64 ≤ (p + BitVec.ofNat 64 j.val - core.reg 10#5).toNat) :
    back.mem.read64 p = core.mem.read64 p :=
  preservedCountWord p (fun j => @extraBorrowKeepsByte core back sub returnedState _ (frame j) (hash j))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2700000 in
private theorem extraNativeCountPreserved {base : Addr} (c : Invocation base) (long : 112 ≤ tailLength c) :
    let s := chosenState c
    let p := lengthCountAddress c
    (extraReturned s).mem.read64 p = (extraEntry s).mem.read64 p := by
  let s := chosenState c
  let core := extraEntry s
  let back := extraReturned s
  let p := lengthCountAddress c
  have d := ordinaryExtraDispatch c long
  have admit : Subcall core 1#64 := ordinaryExtraSubcall c long
  have stack : localBase core = c.view.reg 2#5 - 1184#64 := by
    change core.reg 2#5 - 752#64 = _
    rw [d.stack, BitVec.sub_sub]
    rfl
  have shape : back = returned core 1 := rfl
  have frame (j : Fin 8) : outsideFrame core (p + BitVec.ofNat 64 j.val) := by
    unfold outsideFrame
    rw [stack]
    exact (updateCountGaps (c.view.reg 2#5) j).2.1
  have hash (j : Fin 8) : 64 ≤ (p + BitVec.ofNat 64 j.val - core.reg 10#5).toNat := by
    rw [show core.reg 10#5 = _ from d.state]
    exact (updateCountGaps (c.view.reg 2#5) j).2.2.1
  exact extraCallCountPreserved core back admit shape p frame hash

private theorem countNotCleared (back after : Arm64.Memory) (p payload : Addr)
    (write : after = Crypto.HMACSHA256.ARM64.writeWords back payload (fun _ => 0#64) 14)
    (outside : ∀ j : Fin 8, 112 ≤ (p + BitVec.ofNat 64 j.val - payload).toNat) :
    after.read64 p = back.read64 p := by
  apply preservedCountWord
  intro j
  let b := p + BitVec.ofNat 64 j.val
  exact (congrArg (fun m : Arm64.Memory => m.cells b) write).trans
    (writeWords_outside back payload (fun _ => 0#64) 14 b (outside j))

set_option maxRecDepth 16384 in
private theorem extraClearCountPreserved {base : Addr} (c : Invocation base) (long : 112 ≤ tailLength c) :
    let s := chosenState c
    let p := lengthCountAddress c
    (extraCleared s).mem.read64 p = (extraReturned s).mem.read64 p := by
  let s := chosenState c
  let back := extraReturned s
  let p := lengthCountAddress c
  have native := ordinaryExtraSubcall c long
  have buf : back.reg 18#5 = c.view.reg 2#5 - 320#64 + 72#64 :=
    (native.abi.saved 3).trans ((extraPreservedBuffer s).trans (ordinarySelectedView c).buffer)
  have write : (extraCleared s).mem =
      Crypto.HMACSHA256.ARM64.writeWords back.mem (back.reg 18#5) (fun _ => 0#64) 14 := (clearSecondBlock back).2
  have gap (j : Fin 8) : 112 ≤ (p + BitVec.ofNat 64 j.val - back.reg 18#5).toNat := by
    rw [buf]
    exact (by decide : 112 ≤ 128).trans (updateCountGaps (c.view.reg 2#5) j).2.2.2.1
  exact countNotCleared back.mem (extraCleared s).mem p (back.reg 18#5) write gap

set_option maxRecDepth 16384 in
private theorem extraKeepsCount {base : Addr} (c : Invocation base) (long : 112 ≤ tailLength c) :
    let p := lengthCountAddress c
    (extraCleared (chosenState c)).mem.read64 p = (chosenState c).mem.read64 p :=
  (extraClearCountPreserved c long).trans ((extraNativeCountPreserved c long).trans (extraSetupCountPreserved c))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2200000 in
theorem ordinaryLengthCount {base : Addr} (c : Invocation base) :
    (lengthEntry c).mem.read64 ((lengthEntry c).reg 8#5 + 64#64) = BitVec.ofNat 64 c.message.bytes.size := by
  let p := c.view.reg 2#5 - 320#64 + 64#64
  let get := fun u : CPU => u.mem.read64 p
  have before := ordinarySelectedView c
  have prior : get (chosenState c) = BitVec.ofNat 64 c.message.bytes.size :=
    (congrArg (fun a : Addr => (chosenState c).mem.read64 (a + 64#64)) before.context).symm.trans before.count
  have now := ordinaryLengthGeometry c
  have keep : get (lengthEntry c) = get (chosenState c) := by
    by_cases short : c.message.bytes.size % 128 < 112
    · exact congrArg get (show lengthEntry c = chosenState c from if_pos short)
    · exact (congrArg get (show lengthEntry c = extraCleared (chosenState c) from if_neg short)).trans
        (extraKeepsCount c (Nat.le_of_not_gt short))
  exact (congrArg (fun a : Addr => (lengthEntry c).mem.read64 (a + 64#64)) now.context).trans (keep.trans prior)

end Crypto.SHA512Blocks.RISCV64.Caller
