import Proofs.SHA512Blocks.RISCV64OrdinaryTailReference

namespace Crypto.SHA512Blocks.RISCV64.Caller

set_option backward.isDefEq.respectTransparency true

open Crypto.RISCV64 (CPU Addr)
open Crypto.SHA512Block.RISCV64
open Crypto.Poly1305.RISCV64 (execute caller_return_memory caller_enter_execution savedBase)
open Crypto.Reference.SHA512Block (State initial compress)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.SHA512OneShot.RISCV64 (tailCopySetup_effect)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

abbrev prefixHash {base : Addr} (c : Invocation base) : State :=
  (messageBlocks c.message.bytes.data).foldl (fun h block => compress block h) initial

abbrev ordinaryHashAddr {base : Addr} (c : Invocation base) := c.view.reg 2#5 - 320#64

private theorem hashNotInBuffer (sp : Addr) (i j : Fin 8) :
    128 ≤ (sp - 320#64 + wordOffset i.val + BitVec.ofNat 64 j.val - (sp - 320#64 + 72#64)).toNat := by
  have delta (x a b : Addr) : x + a - (x + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      x + a = a + x := by ac_rfl
      _ = (a - b + b) + x := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (x + b) := by ac_rfl
  simp only [wordOffset, BitVec.sub_eq_add_neg sp, BitVec.add_assoc, delta]
  revert i j
  decide +kernel

private theorem updateSaveKeepsInitial (up init : CPU) (p : Addr)
    (input : up.mem = init.mem) (away : 104 ≤ (p - savedBase up).toNat) :
    (execute (Crypto.Poly1305.RISCV64.callerEnter 0) up).mem.cells p = init.mem.cells p :=
  (congrArg (fun m : Arm64.Memory => m.cells p) (caller_enter_execution up 0).2.2).trans
    ((writeWords_outside up.mem _ (fun i => up.reg (frameSlot i).register) 13 p away).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) input))

private theorem savedUpdateBase {base : Addr} (c : Invocation base) :
    savedBase (updateEntry c.view) = c.view.reg 2#5 - 432#64 := by
  rw [savedBase, (ordinaryUpdateCursor c).2.2.1, BitVec.sub_sub]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem gatedIVKeepsByte {base : Addr} (c : Invocation base) (p : Addr)
    (countAway : 8 ≤ (p - (c.view.reg 2#5 - 320#64 + 64#64)).toNat)
    (saveAway : 104 ≤ (p - (c.view.reg 2#5 - 432#64)).toNat) :
    (gated (updateEntry c.view)).mem.cells p = (initialized c.view).mem.cells p :=
  (gateKeepsSaved c p countAway).trans
    (updateSaveKeepsInitial (updateEntry c.view) (initialized c.view) p
      (seedWrapperUpdate_effect (initialized c.view)).1.mem
      (Eq.mpr (congrArg (fun a : Addr => 104 ≤ (p - a).toNat) (savedUpdateBase c)) saveAway))

private theorem afterBlocksEmptyWord (s : CPU) (p : Addr) (h : fullCount s = 0#64) :
    (afterBlocks s).mem.read64 p = (gated s).mem.read64 p :=
  congrArg (fun u : CPU => u.mem.read64 p) (if_pos h)

private theorem afterBlocksNonemptyWord (s : CPU) (p : Addr) (h : fullCount s ≠ 0#64) :
    (afterBlocks s).mem.read64 p = (returned (fullEntry s) (fullCount s).toNat).mem.read64 p :=
  congrArg (fun u : CPU => u.mem.read64 p) (if_neg h)

private theorem gateWordFromCells (gate init : Arm64.Memory) (p : Addr) (v : Addr)
    (cells : ∀ j : Fin 8, gate.cells (p + BitVec.ofNat 64 j.val) = init.cells (p + BitVec.ofNat 64 j.val))
    (initialWord : init.read64 p = v) : gate.read64 p = v :=
  (read64_eq_of_cells p cells).trans initialWord

private theorem initReadAt {base : Addr} (c : Invocation base) (i : Fin 8) :
    (initialized c.view).mem.read64 (ordinaryHashAddr c + wordOffset i.val) = initial.words.get i :=
  (congrArg (fun q : Addr => (initialized c.view).mem.read64 (q + wordOffset i.val))
    (initContext c)).symm.trans ((seedInitCall_result _ (wrapperInitSail_fromCaller c).data).words i)

private theorem emptyPrefix {base : Addr} (c : Invocation base)
    (empty : fullCount (updateEntry c.view) = 0#64) : prefixHash c = initial := by
  have absent : (messageBlocks c.message.bytes.data).length = 0 := by
    rw [messageBlocks_length]
    exact (logicalCountSize c).symm.trans (congrArg BitVec.toNat empty)
  unfold prefixHash
  rw [show messageBlocks c.message.bytes.data = [] from List.length_eq_zero_iff.mp absent]
  rfl

private theorem gateReadAt {base : Addr} (c : Invocation base) (i : Fin 8) :
    (gated (updateEntry c.view)).mem.read64 (ordinaryHashAddr c + wordOffset i.val) = initial.words.get i := by
  let p := ordinaryHashAddr c + wordOffset i.val
  apply gateWordFromCells (gated (updateEntry c.view)).mem (initialized c.view).mem p
    (initial.words.get i) _ (initReadAt c i)
  intro j
  have range := hashSlotDeltas (c.view.reg 2#5) i j
  exact gatedIVKeepsByte c (p + BitVec.ofNat 64 j.val) range.2.1 range.2.2

private theorem preserveEmptyWord (s : CPU) (p v w : Addr) (h : fullCount s = 0#64)
    (value : (gated s).mem.read64 p = v) (same : w = v) :
    (afterBlocks s).mem.read64 p = w :=
  (afterBlocksEmptyWord s p h).trans (value.trans same.symm)

private theorem preserveNonemptyWord (s : CPU) (p q value : Addr) (h : fullCount s ≠ 0#64)
    (address : q = p) (result : (returned (fullEntry s) (fullCount s).toNat).mem.read64 q = value) :
    (afterBlocks s).mem.read64 p = value :=
  (afterBlocksNonemptyWord s p h).trans
    ((congrArg (returned (fullEntry s) (fullCount s).toNat).mem.read64 address).symm.trans result)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem ordinaryAfterBlocksHash {base : Addr} (c : Invocation base) (i : Fin 8) :
    (afterBlocks (updateEntry c.view)).mem.read64 (ordinaryHashAddr c + wordOffset i.val) =
      (prefixHash c).words.get i := by
  let up := updateEntry c.view
  let p := ordinaryHashAddr c + wordOffset i.val
  let core := fullEntry up
  let w := (prefixHash c).words.get i
  by_cases empty : fullCount up = 0#64
  · exact preserveEmptyWord up p (initial.words.get i) w empty (gateReadAt c i)
      (congrArg (fun h : State => h.words.get i) (emptyPrefix c empty))
  · exact preserveNonemptyWord up p (core.reg 10#5 + wordOffset i.val) w empty
      (congrArg (· + wordOffset i.val) (ordinaryBlockDispatch c empty).context) (ordinaryBlockPrefix c empty i)

private theorem wrapperArgsMemory (s : CPU) : (execute wrapperFinalArgs s).mem = s.mem := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem ordinaryMarkedHash {base : Addr} (c : Invocation base) (i : Fin 8) :
    (markEntry c).mem.read64 (ordinaryHashAddr c + wordOffset i.val) = (prefixHash c).words.get i := by
  let before := afterBlocks (updateEntry c.view)
  let start := tailStart before
  let p := ordinaryHashAddr c + wordOffset i.val
  let n := tailLength c
  let fin := arbitraryFinalEntry c.view c.message.bytes.size
  let expected := (prefixHash c).words.get i
  have setup := ordinaryTailSetup c
  have target : start.reg 7#5 = ordinaryHashAddr c + 72#64 :=
    (tailCopySetup_effect before).destination.trans (congrArg (· + 72#64) (ordinaryTailEntry c).context)
  have away (j : Fin 8) : n ≤ (p + BitVec.ofNat 64 j.val - start.reg 7#5).toNat := by
    rw [target]
    exact setup.memory.fit.trans (hashNotInBuffer (c.view.reg 2#5) i j)
  have copied := tailStatusKeepsWord (before := before) (n := n) setup.memory p expected away (ordinaryAfterBlocksHash c i)
  have ret : (tailReturned before n).mem.read64 p = expected :=
    (congrArg (fun m : Arm64.Memory => m.read64 p) (caller_return_memory 0 (tailStatus before n))).trans copied
  have finalMem : fin.mem = (tailReturned before n).mem := wrapperArgsMemory (tailReturned before n)
  have frame : savedBase fin = c.view.reg 2#5 - 432#64 := by
    rw [savedBase, show fin.reg 2#5 = _ from (ordinaryFinalEntry c).stack, BitVec.sub_sub]
    rfl
  have after : (markEntry c).mem = _ := (caller_enter_execution fin 0).2.2
  have word : (markEntry c).mem.read64 p = fin.mem.read64 p := by
    apply read64_eq_of_cells
    intro j
    let b := p + BitVec.ofNat 64 j.val
    have safe : 104 ≤ (b - savedBase fin).toNat := by rw [frame]; exact (hashSlotDeltas (c.view.reg 2#5) i j).2.2
    exact (congrArg (fun m : Arm64.Memory => m.cells b) after).trans
      (writeWords_outside fin.mem (savedBase fin) (fun k => fin.reg (frameSlot k).register) 13 b safe)
  exact word.trans ((congrArg (fun m : Arm64.Memory => m.read64 p) finalMem).trans ret)

end Crypto.SHA512Blocks.RISCV64.Caller
