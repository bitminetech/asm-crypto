import Proofs.SHA512Blocks.RISCV64OrdinaryPrefixReference
import Proofs.SHA512Blocks.RISCV64OrdinaryBlockPadding
import Proofs.SHA512Blocks.RISCV64OrdinaryFinalFrame
import Proofs.SHA512Blocks.RISCV64SingleCallReference
import Proofs.SHA512Block.RISCV64SeedOutputReference

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (clearSecondBlock)
open Crypto.Reference.SHA512Block (State compress)
open Crypto.Reference.SHA512Digest (paddedRemainder firstPadBlock lastPadBlock hash_after_padding)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

abbrev beforeLastHash {base : Addr} (c : Invocation base) : State :=
  if tailLength c < 112 then prefixHash c else compress (firstPadBlock c.message.bytes.data) (prefixHash c)

private theorem hashSlotsApart (sp : Addr) (i j : Fin 8) :
    let p := sp - 320#64 + wordOffset i.val + BitVec.ofNat 64 j.val
    8 ≤ (p - (sp - 432#64 + 104#64)).toNat ∧ 128 ≤ (p - (sp - 320#64 + 72#64)).toNat := by
  have delta (x a b : Addr) : x + a - (x + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      x + a = a + x := by ac_rfl
      _ = (a - b + b) + x := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (x + b) := by ac_rfl
  simp only [wordOffset, BitVec.sub_eq_add_neg sp, BitVec.add_assoc, delta]
  revert i j
  decide +kernel

private theorem hashWordThroughStore (core ready before : Arm64.Memory) (args count q : Addr)
    (write : core = ready.write64 args count) (prior : ready = before)
    (safe : ∀ j : Fin 8, 8 ≤ (q + BitVec.ofNat 64 j.val - args).toNat) :
    core.read64 q = before.read64 q := by
  apply read64_eq_of_cells
  intro j
  let p := q + BitVec.ofNat 64 j.val
  exact (congrArg (fun m : Arm64.Memory => m.cells p) write).trans
    ((preservesOtherWord ready args count p (safe j)).trans (congrArg (fun m : Arm64.Memory => m.cells p) prior))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem activeFirstHash {base : Addr} (c : Invocation base) (long : 112 ≤ tailLength c) (i : Fin 8) :
    let core := extraEntry (chosenState c)
    core.mem.read64 (core.reg 10#5 + wordOffset i.val) = (prefixHash c).words.get i := by
  let s := chosenState c
  let before := extraBuffers s
  let core := extraEntry s
  let p := ordinaryHashAddr c + wordOffset i.val
  have site := ordinarySelectedView c
  have d := ordinaryExtraDispatch c long
  have prep := passBuffers_effect s
  have addr : core.reg 10#5 + wordOffset i.val = p := congrArg (· + wordOffset i.val) d.state
  have frame : before.reg 2#5 = c.view.reg 2#5 - 432#64 := prep.2.1.trans site.stack
  have written : core.mem = before.mem.write64 (before.reg 2#5 + 104#64) (before.reg 12#5) :=
    (extraDispatch_effect before).2.2.2.2.2.2
  have past (j : Fin 8) : 8 ≤ (p + BitVec.ofNat 64 j.val - (before.reg 2#5 + 104#64)).toNat := by
    rw [frame]; exact (hashSlotsApart (c.view.reg 2#5) i j).1
  have word := hashWordThroughStore core.mem before.mem s.mem (before.reg 2#5 + 104#64) (before.reg 12#5) p
    written prep.2.2.2.2.2 past
  have preserved := read64_eq_of_cells (m := s.mem) (n := (markEntry c).mem) p
    (fun j => ordinarySelectedKeepsCell c _ (hashSlotsApart (c.view.reg 2#5) i j).2)
  exact (congrArg core.mem.read64 addr).trans (word.trans (preserved.trans (ordinaryMarkedHash c i)))

private theorem clearKeepsHash (before after : Arm64.Memory) (buffer p : Addr)
    (wrote : after = Crypto.HMACSHA256.ARM64.writeWords before buffer (fun _ => 0#64) 14)
    (gap : ∀ j : Fin 8, 112 ≤ (p + BitVec.ofNat 64 j.val - buffer).toNat) :
    after.read64 p = before.read64 p := by
  apply read64_eq_of_cells
  intro j
  exact (congrArg (fun m : Arm64.Memory => m.cells (p + BitVec.ofNat 64 j.val)) wrote).trans
    (writeWords_outside before buffer _ 14 _ (gap j))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem ordinaryLengthHash {base : Addr} (c : Invocation base) (i : Fin 8) :
    (lengthEntry c).mem.read64 (ordinaryHashAddr c + wordOffset i.val) = (beforeLastHash c).words.get i := by
  let s := chosenState c
  let p := ordinaryHashAddr c + wordOffset i.val
  let want := fun u : CPU => u.mem.read64 p
  by_cases short : tailLength c < 112
  · have shape : lengthEntry c = s := if_pos short
    have prior := read64_eq_of_cells (m := s.mem) (n := (markEntry c).mem) p
      (fun j => ordinarySelectedKeepsCell c _ (hashSlotsApart (c.view.reg 2#5) i j).2)
    have reference : beforeLastHash c = prefixHash c := if_pos short
    exact (congrArg want shape).trans (prior.trans ((ordinaryMarkedHash c i).trans
      (congrArg (fun h : State => h.words.get i) reference).symm))
  · have long := Nat.le_of_not_gt short
    let core := extraEntry s
    let back := extraReturned s
    let clear := extraCleared s
    have view := ordinarySelectedView c
    have place := ordinaryExtraDispatch c long
    have sub := ordinaryExtraSubcall c long
    have hash := sub.singleBlock (paddedRemainder c.message.bytes.data) 0 (prefixHash c)
      (fun j fit => by simpa only [Nat.zero_add] using ordinaryFirstBlockByte c long j fit) (activeFirstHash c long) i
    have slot : core.reg 10#5 + wordOffset i.val = p := congrArg (· + wordOffset i.val) place.state
    have result : back.mem.read64 p = (compress (firstPadBlock c.message.bytes.data) (prefixHash c)).words.get i :=
      (congrArg back.mem.read64 slot).symm.trans hash
    have whereBuffer : back.reg 18#5 = ordinaryPadBuffer c := (sub.abi.saved 3).trans
      ((extraPreservedBuffer s).trans view.buffer)
    have safe (j : Fin 8) : 112 ≤ (p + BitVec.ofNat 64 j.val - back.reg 18#5).toNat := by
      rw [whereBuffer]
      exact (by decide : 112 ≤ 128).trans (hashSlotsApart (c.view.reg 2#5) i j).2
    have cleared : clear.mem.read64 p = back.mem.read64 p :=
      clearKeepsHash back.mem clear.mem (back.reg 18#5) p (clearSecondBlock back).2 safe
    have inv : lengthEntry c = clear := if_neg short
    have reference : beforeLastHash c = compress (firstPadBlock c.message.bytes.data) (prefixHash c) := if_neg short
    exact (congrArg want inv).trans (cleared.trans (result.trans (congrArg (fun h : State => h.words.get i) reference).symm))

private theorem hashWordFromCells (core before : Arm64.Memory) (original actual value : Addr)
    (location : actual = original)
    (kept : ∀ j : Fin 8, core.cells (original + BitVec.ofNat 64 j.val) = before.cells (original + BitVec.ofNat 64 j.val))
    (word : before.read64 original = value) :
    core.read64 actual = value :=
  (congrArg core.read64 location).trans ((read64_eq_of_cells original kept).trans word)

private abbrev hashWordAddress {base : Addr} (c : Invocation base) (i : Fin 8) :=
  ordinaryHashAddr c + wordOffset i.val

private theorem lastSetupKeepsCell {base : Addr} (c : Invocation base) (p : Addr)
    (safeArgs : 8 ≤ (p - (c.view.reg 2#5 - 432#64 + 104#64)).toNat)
    (safeLength : 128 ≤ (p - (c.view.reg 2#5 - 320#64 + 72#64)).toNat) :
    (lastEntry (lengthEntry c)).mem.cells p = (lengthEntry c).mem.cells p :=
  (ordinaryLastArgsKeepCell c p safeArgs).trans (ordinaryEncodedLengthKeepsCell c p safeLength)

private theorem lastSetupPreservesByte {base : Addr} (c : Invocation base) (i j : Fin 8) :
    (lastEntry (lengthEntry c)).mem.cells (hashWordAddress c i + BitVec.ofNat 64 j.val) =
      (lengthEntry c).mem.cells (hashWordAddress c i + BitVec.ofNat 64 j.val) :=
  let gap := hashSlotsApart (c.view.reg 2#5) i j
  lastSetupKeepsCell c (hashWordAddress c i + BitVec.ofNat 64 j.val) gap.1 gap.2

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem ordinaryCompressorHash {base : Addr} (c : Invocation base) (i : Fin 8) :
    let core := lastEntry (lengthEntry c)
    core.mem.read64 (core.reg 10#5 + wordOffset i.val) = (beforeLastHash c).words.get i :=
  hashWordFromCells (lastEntry (lengthEntry c)).mem (lengthEntry c).mem
    (hashWordAddress c i) ((lastEntry (lengthEntry c)).reg 10#5 + wordOffset i.val)
    ((beforeLastHash c).words.get i) (congrArg (· + wordOffset i.val) (ordinaryLastDispatch c).state)
    (lastSetupPreservesByte c i) (ordinaryLengthHash c i)

private abbrev ordinaryFinalHash {base : Addr} (c : Invocation base) : State :=
  compress (lastPadBlock c.message.bytes.data) (beforeLastHash c)

private theorem afterDigestReset (s : CPU) : (execute resetIndexCode s).mem = s.mem := rfl

private theorem digestStateWord (start back : Arm64.Memory) (location original expected : Addr)
    (memory : start = back) (address : location = original)
    (value : back.read64 original = expected) : start.read64 location = expected :=
  (congrArg (fun m : Arm64.Memory => m.read64 location) memory).trans
    ((congrArg back.read64 address).trans value)

private theorem digestStateOffset (sp : Addr) : sp - 1184#64 + 864#64 = sp - 320#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem ordinaryDigestWord {base : Addr} (c : Invocation base) (j : Fin 8) :
    hashValue (lastDigest (lengthEntry c)) j.val = (ordinaryFinalHash c).words.get j := by
  let s := lengthEntry c
  let offset := if tailLength c < 112 then 0 else 128
  let core := lastEntry s
  let back := lastReturned s
  let start := lastDigest s
  have call := ordinaryLastSubcall c
  have expected := call.singleBlock (paddedRemainder c.message.bytes.data) offset (beforeLastHash c)
    (ordinaryLastBlockByte c) (ordinaryCompressorHash c) j
  have shape := ordinaryDigestGeometry c
  have dispatch := ordinaryLastDispatch c
  have p : start.reg 8#5 = core.reg 10#5 :=
    shape.hash.trans ((digestStateOffset (c.view.reg 2#5)).trans dispatch.state.symm)
  exact digestStateWord start.mem back.mem (hashSlot start j.val) (core.reg 10#5 + wordOffset j.val)
    ((ordinaryFinalHash c).words.get j) (afterDigestReset back) (congrArg (· + wordOffset j.val) p) expected

private theorem ordinaryFinalHash_reference {base : Addr} (c : Invocation base) :
    Crypto.Reference.SHA512Digest.hash c.message.bytes.data = (ordinaryFinalHash c).bytes :=
  hash_after_padding c.message.bytes.data (prefixHash c) rfl

private theorem emittedDigestByte (start : CPU) (expected : State) (i : Fin 64) (output : Addr)
    (atOutput : start.reg 9#5 = output)
    (index : start.reg 5#5 = 0#64) (disjoint : DigestDisjoint start)
    (words : ∀ j : Fin 8, hashValue start j.val = expected.words.get j) :
    (emitDigest start 8).mem.read8 (output + BitVec.ofNat 64 i.val) = expected.bytes[i.val].toBitVec :=
  (congrArg (fun p : Addr => (emitDigest start 8).mem.read8 (p + BitVec.ofNat 64 i.val)) atOutput).symm.trans
    (digestOutput_reference start (emitDigest start 8) expected (emitDigest_effect start index disjoint 8 (by decide)) words i)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem ordinaryDigestReference {base : Addr} (c : Invocation base) (i : Fin 64) :
    (emitted (lengthEntry c)).mem.read8 (c.view.reg 11#5 + BitVec.ofNat 64 i.val) =
      (Crypto.Reference.SHA512Digest.hash c.message.bytes.data)[i.val].toBitVec := by
  have shape := ordinaryDigestGeometry c
  have byte := emittedDigestByte (lastDigest (lengthEntry c)) (ordinaryFinalHash c) i (c.view.reg 11#5)
    shape.output shape.index (ordinaryDigestMemory c).disjoint (ordinaryDigestWord c)
  exact byte.trans (congrArg (fun v : Vector UInt8 64 => v[i.val].toBitVec) (ordinaryFinalHash_reference c)).symm

end Crypto.SHA512Blocks.RISCV64.Caller
