import Proofs.SHA512Blocks.RISCV64OrdinaryFinalSave

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (tailCopySetup_effect)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

theorem updateCountGaps (sp : Addr) (j : Fin 8) :
    let b := sp - 320#64 + 64#64 + BitVec.ofNat 64 j.val
    8 ≤ (b - (sp - 432#64 + 104#64)).toNat ∧
      752 ≤ (b - (sp - 1184#64)).toNat ∧ 64 ≤ (b - (sp - 320#64)).toNat ∧
      128 ≤ (b - (sp - 320#64 + 72#64)).toNat ∧ 104 ≤ (b - (sp - 432#64)).toNat := by
  have delta (x a b : Addr) : x + a - (x + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      x + a = a + x := by ac_rfl
      _ = (a - b + b) + x := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (x + b) := by ac_rfl
  simp only [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, delta]
  revert j
  decide +kernel

private theorem readJustWritten (m : Arm64.Memory) (p v : Addr) : (m.write64 p v).read64 p = v := by
  simpa only [writeWords, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    writeWords_word m p (fun _ => v) 1 0 (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem gateCount {base : Addr} (c : Invocation base) :
    (gated (updateEntry c.view)).mem.read64 (c.view.reg 2#5 - 320#64 + 64#64) =
      BitVec.ofNat 64 c.message.bytes.size := by
  let up := updateEntry c.view
  let old := c.updateSaved
  let value := BitVec.ofNat 64 c.message.bytes.size
  let p := old.reg 10#5 + 64#64
  have location : p = c.view.reg 2#5 - 320#64 + 64#64 := congrArg (· + 64#64) (ordinarySavedRegs c).2.1
  have descriptor := descriptorEffect old value (ordinarySavedCount c) (ordinarySavedEncoding c).count
  have written : (gated up).mem = old.mem.write64 p value :=
    (gateEffect (described up)).2.2.2.2.2.1.trans descriptor.2.2.2.2.2
  exact (congrArg ((gated up).mem.read64) location).symm.trans
    ((congrArg (fun m : Arm64.Memory => m.read64 p) written).trans (readJustWritten old.mem p value))

private theorem joinCountWord (out core site gate : Arm64.Memory) (sp a v : Addr)
    (first : ∀ b : Addr, 752 ≤ (b - (sp - 1184#64)).toNat → 64 ≤ (b - (sp - 320#64)).toNat →
      out.cells b = core.cells b)
    (written : core = site.write64 a v)
    (arg : a = sp - 432#64 + 104#64) (prior : site = gate) :
    let p := sp - 320#64 + 64#64
    out.read64 p = gate.read64 p := by
  let p := sp - 320#64 + 64#64
  apply read64_eq_of_cells
  intro j
  let b := p + BitVec.ofNat 64 j.val
  have gaps := updateCountGaps sp j
  have away : 8 ≤ (b - a).toNat := (congrArg (fun q : Addr => 8 ≤ (b - q).toNat) arg).mpr gaps.1
  exact (first b gaps.2.1 gaps.2.2.1).trans ((congrArg (fun m : Arm64.Memory => m.cells b) written).trans
    ((preservesOtherWord site a v b away).trans (congrArg (fun m : Arm64.Memory => m.cells b) prior)))

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
private theorem returnedKeepsCell {base : Addr} (c : Invocation base)
    (positive : fullCount (updateEntry c.view) ≠ 0#64) (b : Addr)
    (frameAway : 752 ≤ (b - (c.view.reg 2#5 - 1184#64)).toNat)
    (stateAway : 64 ≤ (b - (c.view.reg 2#5 - 320#64)).toNat) :
    (returned (fullEntry (updateEntry c.view)) (fullCount (updateEntry c.view)).toNat).mem.cells b =
      (fullEntry (updateEntry c.view)).mem.cells b := by
  let core := fullEntry (updateEntry c.view)
  have launch := ordinaryBlockDispatch c positive
  have sub := ordinaryBlockSubcall c positive
  have stack : localBase core = c.view.reg 2#5 - 1184#64 := by
    unfold localBase reservedStack
    rw [show core.reg 2#5 = _ from launch.stack, BitVec.sub_sub]
    rfl
  have inside : outsideFrame core b := by
    unfold outsideFrame
    rw [stack]
    exact frameAway
  have away := (congrArg (fun q : Addr => 64 ≤ (b - q).toNat) launch.context).mpr stateAway
  exact subcallKeepsOutside sub b inside away

private theorem fullEntry_memory (up : CPU) :
    let site := fullPrepared up
    (fullEntry up).mem = site.mem.write64 (site.reg 2#5 + 104#64) (site.reg 12#5) :=
  directMemory (fullPrepared up)

attribute [local irreducible] returned fullEntry fullCount in
set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem fullKeepsCount {base : Addr} (c : Invocation base)
    (active : fullCount (updateEntry c.view) ≠ 0#64) :
    let up := updateEntry c.view
    let p := c.view.reg 2#5 - 320#64 + 64#64
    (returned (fullEntry up) (fullCount up).toNat).mem.read64 p = (gated up).mem.read64 p := by
  let up := updateEntry c.view
  let core := fullEntry up
  let site := fullPrepared up
  let sp := c.view.reg 2#5
  let p := sp - 320#64 + 64#64
  have slot : site.reg 2#5 = sp - 432#64 :=
    (bufferEffect (gated up)).2.1.trans (ordinaryUpdateGate_view c).stack
  let arg := site.reg 2#5 + 104#64
  have argAt : arg = sp - 432#64 + 104#64 := congrArg (· + 104#64) slot
  have written : core.mem = site.mem.write64 arg (site.reg 12#5) := fullEntry_memory up
  have before : site.mem = (gated up).mem := (bufferEffect (gated up)).2.2.2.2.2
  have prior := returnedKeepsCell c active
  have joined := joinCountWord (returned (fullEntry (updateEntry c.view)) (fullCount (updateEntry c.view)).toNat).mem
    (fullEntry (updateEntry c.view)).mem site.mem (gated up).mem (c.view.reg 2#5)
    arg (site.reg 12#5) prior written argAt before
  exact joined

private theorem afterBlocksCount {base : Addr} (c : Invocation base) :
    (afterBlocks (updateEntry c.view)).mem.read64 (c.view.reg 2#5 - 320#64 + 64#64) =
      BitVec.ofNat 64 c.message.bytes.size := by
  let up := updateEntry c.view
  let p := c.view.reg 2#5 - 320#64 + 64#64
  by_cases empty : fullCount up = 0#64
  · exact (congrArg (fun u : CPU => u.mem.read64 p) (show afterBlocks up = gated up from if_pos empty)).trans (gateCount c)
  · have ran : afterBlocks up = returned (fullEntry up) (fullCount up).toNat := if_neg empty
    exact (congrArg (fun u : CPU => u.mem.read64 p) ran).trans ((fullKeepsCount c empty).trans (gateCount c))

private theorem wrapperFinalKeepsMemory (state : CPU) : (execute wrapperFinalArgs state).mem = state.mem := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2600000 in
theorem ordinaryFinalCount {base : Addr} (c : Invocation base) :
    let entered := seedFinalizeEntered (arbitraryFinalEntry c.view c.message.bytes.size)
    entered.mem.read64 (entered.reg 10#5 + 64#64) = BitVec.ofNat 64 c.message.bytes.size := by
  let before := afterBlocks (updateEntry c.view)
  let start := tailStart before
  let p := c.view.reg 2#5 - 320#64 + 64#64
  let fin := arbitraryFinalEntry c.view c.message.bytes.size
  let entered := seedFinalizeEntered fin
  have setup := ordinaryTailSetup c
  have target : start.reg 7#5 = c.view.reg 2#5 - 320#64 + 72#64 :=
    (tailCopySetup_effect before).destination.trans (congrArg (· + 72#64) (ordinaryTailEntry c).context)
  have gap (j : Fin 8) : tailLength c ≤ (p + BitVec.ofNat 64 j.val - start.reg 7#5).toNat :=
    setup.memory.fit.trans ((congrArg (fun q : Addr => 128 ≤ (p + BitVec.ofNat 64 j.val - q).toNat) target).mpr
      (updateCountGaps (c.view.reg 2#5) j).2.2.2.1)
  have count := tailStatusKeepsWord (before := before) (n := tailLength c) setup.memory p _ gap (afterBlocksCount c)
  let done := tailReturned before (tailLength c)
  have returned : done.mem.read64 p = BitVec.ofNat 64 c.message.bytes.size :=
    (congrArg (fun m : Arm64.Memory => m.read64 p) (caller_return_memory 0 (tailStatus before (tailLength c)))).trans count
  have phase := ordinaryFinalEntry c
  have finMem : fin.mem = done.mem := wrapperFinalKeepsMemory done
  have regs : entered.regs = (fin.put 2#5 (reservedStack fin 0)).regs := (caller_enter_execution fin 0).1
  have ctx : entered.reg 10#5 = c.view.reg 2#5 - 320#64 := by
    have moved : entered.reg 10#5 = (fin.put 2#5 (reservedStack fin 0)).reg 10#5 := by unfold CPU.reg; rw [regs]
    have same : (fin.put 2#5 (reservedStack fin 0)).reg 10#5 = fin.reg 10#5 := by simp [Crypto.RISCV64.reg_put]
    exact moved.trans (same.trans phase.context)
  have savedSlot : savedBase fin = c.view.reg 2#5 - 432#64 := by
    rw [savedBase, show fin.reg 2#5 = _ from phase.stack, BitVec.sub_sub]
    rfl
  have mem := (caller_enter_execution fin 0).2.2
  have savedCount : entered.mem.read64 p = fin.mem.read64 p := by
    apply read64_eq_of_cells
    intro j
    let b := p + BitVec.ofNat 64 j.val
    have away : 104 ≤ (b - savedBase fin).toNat :=
      (congrArg (fun q : Addr => 104 ≤ (b - q).toNat) savedSlot).mpr (updateCountGaps (c.view.reg 2#5) j).2.2.2.2
    exact (congrArg (fun m : Arm64.Memory => m.cells b) mem).trans
      (writeWords_outside fin.mem (savedBase fin) (fun k => fin.reg (frameSlot k).register) 13 b away)
  exact (congrArg (fun q : Addr => entered.mem.read64 (q + 64#64)) ctx).trans
    (savedCount.trans ((congrArg (fun m : Arm64.Memory => m.read64 p) finMem).trans returned))

end Crypto.SHA512Blocks.RISCV64.Caller
