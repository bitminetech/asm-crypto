import Proofs.SHA512Blocks.RISCV64OrdinaryBlockAdmission
import Proofs.SHA512Blocks.RISCV64UpdateReference

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.Reference.SHA512Block (State initial compress)
open Crypto.Reference.SHA512Blocks (readState)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.SHA512Block.RISCV64
open Crypto.Poly1305.RISCV64 (execute savedBase reservedStack caller_enter_execution)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

set_option maxRecDepth 8192 in
theorem initContext {base : Addr} (c : Invocation base) :
    (initEntry c.view).reg 10#5 = c.view.reg 2#5 - 320#64 := by
  let s := c.view
  have regs := (caller_enter_execution s 208).1
  have stack : (wrapperEntered s).reg 2#5 = (s.put 2#5 (reservedStack s 208)).reg 2#5 := by
    unfold wrapperEntered CPU.reg
    rw [regs]
  exact (seedWrapperInit_effect (wrapperEntered s)).1.ctx.trans (stack.trans (by simp [reservedStack, s]))

theorem directMemory (s : CPU) :
    (directEntry s).mem = s.mem.write64 (s.reg 2#5 + 104#64) (s.reg 12#5) := rfl

theorem preservesOtherWord (m : Arm64.Memory) (atWord value p : Addr)
    (away : 8 ≤ (p - atWord).toNat) :
    (m.write64 atWord value).cells p = m.cells p := by
  have same : m.write64 atWord value = writeWords m atWord (fun _ => value) 1 := by
    simp only [writeWords, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rw [same]
  exact writeWords_outside _ _ _ 1 _ away

theorem hashSlotDeltas (sp : Addr) (i j : Fin 8) :
    let p := sp - 320#64 + wordOffset i.val + BitVec.ofNat 64 j.val
    8 ≤ (p - (sp - 432#64 + 104#64)).toNat ∧
      8 ≤ (p - (sp - 320#64 + 64#64)).toNat ∧
      104 ≤ (p - (sp - 432#64)).toNat := by
  have cancel (p a b : Addr) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  simp only [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, cancel, wordOffset]
  revert i j
  decide +kernel

private theorem combineMemoryCells (a b c d e f : Arm64.Memory) (p : Addr)
    (ab : a.cells p = b.cells p) (bc : b = c) (cd : c.cells p = d.cells p)
    (de : d.cells p = e.cells p) (ef : e = f) : a.cells p = f.cells p :=
  ab.trans ((congrArg (fun m : Arm64.Memory => m.cells p) bc).trans
    (cd.trans (de.trans (congrArg (fun m : Arm64.Memory => m.cells p) ef))))

private theorem combineMemoryWord (a b : Arm64.Memory) (src dst : Addr) (word : Addr)
    (ptr : src = dst) (known : b.read64 dst = word)
    (same : ∀ j : Fin 8, a.cells (dst + BitVec.ofNat 64 j.val) = b.cells (dst + BitVec.ofNat 64 j.val)) :
    a.read64 src = word :=
  (congrArg a.read64 ptr).trans ((read64_eq_of_cells dst same).trans known)

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem ordinaryBlockIVCell {base : Addr} (c : Invocation base) (b : Addr)
    (argAway : 8 ≤ (b - (c.view.reg 2#5 - 432#64 + 104#64)).toNat)
    (countAway : 8 ≤ (b - (c.view.reg 2#5 - 320#64 + 64#64)).toNat)
    (saveAway : 104 ≤ (b - (c.view.reg 2#5 - 432#64)).toNat) :
    (fullEntry (updateEntry c.view)).mem.cells b = (initialized c.view).mem.cells b := by
  let s := c.view
  let up := updateEntry s
  let site := fullPrepared up
  generalize active : fullEntry (updateEntry c.view) = core
  generalize opening : initialized c.view = origin
  have countWord : c.updateSaved.mem.read64 (c.updateSaved.reg 11#5 + 16#64) =
      BitVec.ofNat 64 c.message.bytes.size := (ordinarySavedEncoding c).count
  have descriptorRun := descriptorEffect c.updateSaved _ (ordinarySavedCount c) countWord
  have slot : site.reg 2#5 = s.reg 2#5 - 432#64 :=
    (bufferEffect (gated up)).2.1.trans (ordinaryUpdateGate_view c).stack
  have desc : c.updateSaved.reg 10#5 + 64#64 = s.reg 2#5 - 320#64 + 64#64 :=
    congrArg (· + 64#64) (ordinarySavedRegs c).2.1
  have saved : savedBase up = s.reg 2#5 - 432#64 := by
    unfold savedBase
    rw [show up.reg 2#5 = _ from (ordinaryUpdateCursor c).2.2.1, BitVec.sub_sub]
    rfl
  let arg := site.reg 2#5 + 104#64
  have argAt : arg = s.reg 2#5 - 432#64 + 104#64 := congrArg (· + 104#64) slot
  have argGap : 8 ≤ (b - arg).toNat := (congrArg (fun p => 8 ≤ (b - p).toNat) argAt).mpr argAway
  have native : (fullEntry (updateEntry c.view)).mem = site.mem.write64 arg (site.reg 12#5) := directMemory site
  have launchMemory : core.mem = site.mem.write64 arg (site.reg 12#5) :=
    (congrArg CPU.mem active).symm.trans native
  have wrote : core.mem.cells b = site.mem.cells b :=
    (congrArg (fun m : Arm64.Memory => m.cells b) launchMemory).trans
      (preservesOtherWord site.mem arg (site.reg 12#5) b argGap)
  have preCall : site.mem = (described up).mem :=
    (bufferEffect (gated up)).2.2.2.2.2.trans (gateEffect (described up)).2.2.2.2.2.1
  let countSlot := c.updateSaved.reg 10#5 + 64#64
  let length := BitVec.ofNat 64 c.message.bytes.size
  have countGap : 8 ≤ (b - countSlot).toNat := (congrArg (fun p => 8 ≤ (b - p).toNat) desc).mpr countAway
  have writtenCount : (described up).mem = c.updateSaved.mem.write64 countSlot length :=
    descriptorRun.2.2.2.2.2
  have descKept : (described up).mem.cells b = c.updateSaved.mem.cells b :=
    (congrArg (fun m : Arm64.Memory => m.cells b) writtenCount).trans
      (preservesOtherWord c.updateSaved.mem countSlot length b countGap)
  let words := fun k => up.reg (frameSlot k).register
  have saveGap : 104 ≤ (b - savedBase up).toNat :=
    (congrArg (fun p => 104 ≤ (b - p).toNat) saved).mpr saveAway
  have savedMemory : c.updateSaved.mem = writeWords up.mem (savedBase up) words 13 := (caller_enter_execution up 0).2.2
  have saveKept : c.updateSaved.mem.cells b = up.mem.cells b :=
    (congrArg (fun m : Arm64.Memory => m.cells b) savedMemory).trans
      (writeWords_outside up.mem (savedBase up) words 13 b saveGap)
  have root : up.mem = origin.mem :=
    (seedWrapperUpdate_effect (initialized s)).1.mem.trans (congrArg CPU.mem opening)
  have result : core.mem.cells b = origin.mem.cells b :=
    combineMemoryCells core.mem site.mem (described up).mem c.updateSaved.mem up.mem origin.mem
      b wrote preCall descKept saveKept root
  exact result


private theorem transportActiveCell {origin active root concreteRoot : CPU}
    (h : origin = active) (hRoot : concreteRoot = root) (p : Addr)
    (cell : origin.mem.cells p = concreteRoot.mem.cells p) : active.mem.cells p = root.mem.cells p :=
  (congrArg (fun cpu : CPU => cpu.mem.cells p) h).symm.trans
    (cell.trans (congrArg (fun cpu : CPU => cpu.mem.cells p) hRoot))

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem ordinaryBlockIVWord {base : Addr} (c : Invocation base)
    (nonzero : fullCount (updateEntry c.view) ≠ 0#64) (i : Fin 8) :
    let core := fullEntry (updateEntry c.view)
    core.mem.read64 (core.reg 10#5 + wordOffset i.val) = initial.words.get i := by
  let s := c.view
  let up := updateEntry s
  let site := fullPrepared up
  generalize active : fullEntry (updateEntry c.view) = core
  generalize opening : initialized c.view = origin
  let p := s.reg 2#5 - 320#64 + wordOffset i.val
  have jump := ordinaryBlockDispatch c nonzero
  have first := wrapperInitSail_fromCaller c
  have initialWord : (initialized s).mem.read64 p = initial.words.get i :=
    (congrArg (fun q => (initialized s).mem.read64 (q + wordOffset i.val)) (initContext c)).symm.trans
      ((seedInitCall_result _ first.data).words i)
  have atOrigin : origin.mem.read64 p = initial.words.get i :=
    (congrArg (fun cpu : CPU => cpu.mem.read64 p) opening).symm.trans initialWord
  have actualArg : core.reg 10#5 + wordOffset i.val = p :=
    (congrArg (fun cpu : CPU => cpu.reg 10#5 + wordOffset i.val) active).symm.trans
      (congrArg (· + wordOffset i.val) jump.context)
  have byteAt (j : Fin 8) : core.mem.cells (p + BitVec.ofNat 64 j.val) =
      origin.mem.cells (p + BitVec.ofNat 64 j.val) := by
    let b := p + BitVec.ofNat 64 j.val
    have slots := hashSlotDeltas (s.reg 2#5) i j
    have known := ordinaryBlockIVCell c b slots.1 slots.2.1 slots.2.2
    exact @transportActiveCell (fullEntry (updateEntry c.view)) core origin (initialized c.view) active opening b known
  have result := combineMemoryWord core.mem origin.mem (core.reg 10#5 + wordOffset i.val) p (initial.words.get i)
    actualArg atOrigin byteAt
  exact result


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem ordinaryBlockPrefix {base : Addr} (c : Invocation base)
    (nonzero : fullCount (updateEntry c.view) ≠ 0#64) (i : Fin 8) :
    let core := fullEntry (updateEntry c.view)
    let n := fullCount (updateEntry c.view)
    (returned core n.toNat).mem.read64 (core.reg 10#5 + wordOffset i.val) =
      ((messageBlocks c.message.bytes.data).foldl (fun h block => compress block h) initial).words.get i := by
  let core := fullEntry (updateEntry c.view)
  let n := fullCount (updateEntry c.view)
  let sub := ordinaryBlockSubcall c nonzero
  have count := logicalCountSize c
  obtain ⟨_, path⟩ := ordinaryBlockDispatch_borrowed c nonzero
  have payload (j : Fin (128 * n.toNat)) :
      core.mem.read8 (core.reg 11#5 + BitVec.ofNat 64 j.val) = c.message.bytes.data[j.val]!.toBitVec := by
    have raw : j.val < 128 * (c.message.bytes.size / 128) :=
      Nat.lt_of_lt_of_eq j.isLt (congrArg (fun k => 128 * k) count)
    have lim : 128 * (c.message.bytes.size / 128) ≤ c.message.bytes.size := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    have fits := Nat.lt_of_lt_of_le raw lim
    let p := c.view.reg 10#5 + BitVec.ofNat 64 (c.message.offset + j.val)
    have located : core.reg 11#5 + BitVec.ofNat 64 j.val = p := by
      rw [show core.reg 11#5 = _ from (ordinaryBlockDispatch c nonzero).payload, BitVec.add_assoc, ← BitVec.ofNat_add]
    have here : (c.memory.payload c.message).Contains p := by
      unfold p
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact caller_region_contains_offset _ c.caller.memory.payload_valid j.val fits
    have inInput := c.caller.memory.payload_inside here
    have blocked : ((c.view.mem.perm p).w && !(c.view.mem.perm p).x) = false := by
      cases permitted : ((c.view.mem.perm p).w && !(c.view.mem.perm p).x)
      · rfl
      · rcases c.scoped.write p permitted with digest | frame
        · exact (c.caller.memory.digestInput p ⟨digest, inInput⟩).elim
        · exact (c.caller.memory.frameInput p ⟨frame, inInput⟩).elim
    rw [located]
    refine (read8_of_cell p (path.keepsUnwritable p blocked)).trans
      ((c.encoded.bytes ⟨j.val, fits⟩).trans ?_)
    rw [getElem!_pos c.message.bytes j.val fits, getElem!_pos c.message.bytes.data j.val fits]
    rfl
  have words (j : Fin 8) : (readState (snapshot core n).state).words.get j = initial.words.get j :=
    (state_read64 core.mem (core.reg 10#5) (snapshot core n).state (sub.encoding.1) j).trans
      (ordinaryBlockIVWord c nonzero j)
  have iv : readState (snapshot core n).state = initial := by
    apply (State.mk.injEq ..).mpr
    exact ⟨words 0, words 1, words 2, words 3, words 4, words 5, words 6, words 7⟩
  exact sub.messagePrefix c.message.bytes.data count payload iv i

end Crypto.SHA512Blocks.RISCV64.Caller
