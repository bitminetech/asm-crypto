import Proofs.X25519.RISCV64SwapMask
import Proofs.X25519.RISCV64Latch
import Proofs.X25519.RISCV64WorkChain
import Proofs.X25519.RISCV64SwapCall

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance)
open Crypto.Baseline (Region)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.X25519.Invert.ARM64 (translated_difference)
open Crypto.X25519Cswap (maskWord fieldRegion)
open Crypto.ARM64.Imported (disclosure_region_offset)
open Crypto.X25519.Ladder.ARM64 (exchangeSlots)

def remember : Op := scalar (.add 20 0 21) 2

theorem remember_bytes : decodeAt 218 = some remember := by decide +kernel

private theorem remember_effect (s : CPU) :
    remember.step s = (s.advance 2).put 20 (s.reg 21) := by
  change (s.advance 2).put 20 (s.reg 0 + s.reg 21) = _
  rw [show s.reg 0 = 0#64 from rfl, BitVec.zero_add]

theorem remember_keeps (s : CPU) (r : Reg) (off : r ≠ 20) :
    (remember.step s).reg r = s.reg r := by
  rw [remember_effect, reg_put, reg_advance, if_neg off]
  split
  · next h => subst r; rfl
  · rfl

private theorem branch_keeps (s : CPU) (r : Reg) : (continueRound.step s).reg r = s.reg r := by
  change (if 0 ≤ (s.reg 19#5).toInt then {s with pc := s.pc + (-230#64)} else s.advance 4).reg r = _
  by_cases taken : 0 ≤ (s.reg 19#5).toInt
  · rw [if_pos taken]
    unfold Crypto.RISCV64.CPU.reg
    rfl
  · rw [if_neg taken, reg_advance]

private theorem final_latch_keeps (s : CPU) (r : Reg) (off : r ≠ 19#5) :
    (continueRound.step (decrement.step s)).reg r = s.reg r := by
  rw [branch_keeps, decrement_effect, reg_put, if_neg off, reg_advance]
  split
  · next h => subst r; rfl
  · rfl


private theorem mask_keeps_destination (s : CPU) :
    (run swapMaskCode s).reg 18 = s.reg 18 := by
  simp (config := {decide := true}) [run, swapMaskCode, selectAddress, scalarLoad, shiftLimb, selectBit,
    chooseMask, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, reg_advance]

structure SwapPair (base : Addr) (i j : Fin 24) (swap : Bool) (s out : CPU) : Prop where
  parts : ∃ middle, SwapCall base i .x2 .x3 swap s middle ∧ SwapCall base j .z2 .z3 swap middle out ∧
    middle = Crypto.Poly1305.RISCV64.execute Crypto.X25519Cswap.RISCV64.code (called i s) ∧
    out = Crypto.Poly1305.RISCV64.execute Crypto.X25519Cswap.RISCV64.code (called j middle)
  values : fieldImage out = (fieldImage s).swap swap
  ret : out.pc = base + BitVec.ofNat 64 (callOffset j) + 4
  saved : ∀ r, holdsWorkRegister r → out.reg r = s.reg r
  frame : ∀ p, (∀ slot : Slot, ¬(fieldRegion (s.reg 2 + BitVec.ofNat 64 slot.offset)).Contains p) →
    out.mem.cells p = s.mem.cells p

theorem swap_pair {base : Addr} {s : CPU} (i j : Fin 24) (swap : Bool)
    (planX : argumentsAt i = ⟨.cswap, [.x2, .x3], true⟩)
    (planZ : argumentsAt j = ⟨.cswap, [.z2, .z3], true⟩)
    (adjacent : callOffset i + 4 = prepareOffset j)
    (pc : s.pc = base + BitVec.ofNat 64 (prepareOffset i)) (even : base.toNat % 2 = 0)
    (stack : (⟨s.reg 2, 512⟩ : Region).Valid) (mask : s.reg 9 = maskWord swap) :
    ∃ out, SwapPair base i j swap s out := by
  let middle := Crypto.Poly1305.RISCV64.execute Crypto.X25519Cswap.RISCV64.code (called i s)
  have first : SwapCall base i .x2 .x3 swap s middle :=
    swap_value (call_effect base i s pc) .x2 .x3 planX (by decide) stack (even_resume i even) mask
  have pc' : middle.pc = base + BitVec.ofNat 64 (prepareOffset j) := by
    rw [first.ret, BitVec.add_assoc, ← show BitVec.ofNat 64 4 = (4 : Addr) from rfl, ← BitVec.ofNat_add, adjacent]
  have sp := first.kept 2 (by simp [holdsWorkRegister])
  have nextStack : (⟨middle.reg 2, 512⟩ : Region).Valid := by rwa [sp]
  have second := swap_value (call_effect base j middle pc') .z2 .z3 planZ (by decide) nextStack
    (even_resume j even) ((first.kept 9 (by simp [holdsWorkRegister])).trans mask)
  refine ⟨_, ⟨⟨middle, first, second, rfl, rfl⟩, ?_, second.ret,
    fun r h => (second.kept r h).trans (first.kept r h), ?_⟩⟩
  · rw [second.values, first.values]
    funext slot
    cases swap <;> cases slot <;>
      simp (config := {decide := true}) [exchangeSlots, FieldImage.store, FieldImage.swap]
  · intro p outside
    have premise (slot : Slot) : ¬(fieldRegion (middle.reg 2 + BitVec.ofNat 64 slot.offset)).Contains p := by
      rw [sp]
      exact outside slot
    exact (second.frame p (premise .z2) (premise .z3)).trans (first.frame p (outside .x2) (outside .x3))

structure RoundRun (base : Addr) (s out : CPU) (key : Nat) (i : Fin 255) (previous : Bool) : Prop where
  parts : ∃ swapped worked,
    SwapPair base 0 1 (previous != key.testBit i.val) (run swapMaskCode s) swapped ∧
    WorkCalls base 0 18 (remember.step swapped) worked ∧ out = continueRound.step (decrement.step worked)
  points : project (fieldImage out).residues (key.testBit i.val) =
    ladderStep ((fieldImage s).residues .u) (key.testBit i.val) (project (fieldImage s).residues previous)
  coordinate : (fieldImage out).residues .u = (fieldImage s).residues .u
  pc : out.pc = base + (if 0 < i.val then 170#64 else 404#64)
  counter : out.reg 19 = BitVec.ofNat 64 i.val - 1
  prior : out.reg 20 = BitVec.ofNat 64 (key.testBit i.val).toNat
  stack : out.reg 2 = s.reg 2
  destination : out.reg 18 = s.reg 18
  frame : ∀ p, (∀ slot : Slot, 32 ≤ (p - (s.reg 2 + BitVec.ofNat 64 slot.offset)).toNat) →
    64 ≤ (p - (s.reg 2 - 64#64)).toNat → out.mem.cells p = s.mem.cells p

private theorem work_values {s mid : CPU} {base : Addr} (w : WorkCalls base 0 18 s mid)
    {initial : FieldImage} (previous current : Bool) (select : fieldImage s = initial.swap (previous != current)) :
    project (fieldImage mid).residues current =
      ladderStep (initial.residues .u) current (project initial.residues previous) ∧
      (fieldImage mid).residues .u = initial.residues .u := by
  have transcript := w.fields
  have schedule : (workSchedule.drop 0).take 18 = workSchedule := rfl
  rw [schedule, select] at transcript
  exact transcript.ladder_step

private theorem same_projection {a b : CPU} (same : fieldImage a = fieldImage b)
    (bit : Bool) (value : LadderState) (point : project (fieldImage b).residues bit = value) :
    project (fieldImage a).residues bit = value := by rwa [same]

private theorem same_coordinate {a b : CPU} (same : fieldImage a = fieldImage b) :
    (fieldImage a).residues .u = (fieldImage b).residues .u :=
  congrArg (fun fields : FieldImage => fields.residues .u) same

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem run_round {base : Addr} {s : CPU} (key : Nat) (i : Fin 255) (previous : Bool)
    (pc : s.pc = base + 170#64) (even : base.toNat % 2 = 0) (stack : (⟨s.reg 2, 512⟩ : Region).Valid)
    (index : s.reg 19 = BitVec.ofNat 64 i.val) (old : s.reg 20 = BitVec.ofNat 64 previous.toNat)
    (word : s.mem.read64 (limbAddress s i.val) = scalarLimb key (i.val / 64)) :
    ∃ out, RoundRun base s out key i previous := by
  let marked := run swapMaskCode s
  let bit := key.testBit i.val
  obtain ⟨mask, bitValue, indexKept, sp, memory, pos⟩ := swap_mask_effect s i key previous index old word
  have start : marked.pc = base + BitVec.ofNat 64 (prepareOffset 0) := by
    rw [show marked.pc = _ from pos, pc, BitVec.add_assoc]
    rfl
  have stack' : (⟨marked.reg 2, 512⟩ : Region).Valid := by rw [show marked.reg 2 = _ from sp]; exact stack
  have m : marked.reg 9 = maskWord (previous != bit) := by
    change marked.reg 9 = (if previous != bit then BitVec.allOnes 64 else 0#64) at mask
    cases choice : previous != bit <;> simpa only [choice, maskWord, if_true, if_false, Bool.false_eq_true] using mask
  obtain ⟨swapped, pair⟩ := swap_pair 0 1 (previous != bit) rfl rfl rfl start even stack' m
  let entered := remember.step swapped
  have atField : entered.pc = base + BitVec.ofNat 64 (workPC 0) := by
    change (remember.step swapped).pc = _
    rw [remember_effect]
    change swapped.pc + 2 = _
    rw [pair.ret, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have workSP := remember_keeps swapped 2 (by decide)
  have swapSP := pair.saved 2 (by simp [holdsWorkRegister])
  have workMem : entered.mem = swapped.mem := by change (remember.step swapped).mem = _; rw [remember_effect]; rfl
  have select : fieldImage entered = (fieldImage s).swap (previous != bit) := by
    unfold fieldImage
    rw [show entered.reg 2 = _ from workSP, workMem]
    change fieldImage swapped = _
    rw [pair.values]
    unfold fieldImage
    rw [show marked.reg 2 = _ from sp, show marked.mem = _ from memory]
  obtain ⟨worked, path, latched⟩ := run_work_chain 18 0 (by decide) entered atField even
  obtain ⟨point, coordinate⟩ := work_values path previous bit select
  have count : worked.reg 19 = BitVec.ofNat 64 i.val :=
    (path.saved 19 (by simp [holdsWorkRegister])).trans ((remember_keeps swapped 19 (by decide)).trans
      ((pair.saved 19 (by simp [holdsWorkRegister])).trans (indexKept.trans index)))
  have prior : worked.reg 20 = BitVec.ofNat 64 bit.toNat := by
    rw [path.saved 20 (by simp [holdsWorkRegister])]
    change (remember.step swapped).reg 20 = _
    rw [remember_effect, reg_put]
    change (if (20 : Reg) = 0 then 0 else if (20 : Reg) = 20 then swapped.reg 21 else _) = _
    simp only [show (20 : Reg) ≠ 0 by decide, if_false, if_true]
    exact (pair.saved 21 (by simp [holdsWorkRegister])).trans bitValue
  let out := continueRound.step (decrement.step worked)
  obtain ⟨next, decrement, noWrite⟩ := latch_effect worked i count
  have lastSP := final_latch_keeps worked 2 (by decide)
  have image : fieldImage out = fieldImage worked := by
    unfold fieldImage
    rw [show out.reg 2 = _ from lastSP, show out.mem = _ from noWrite]
  have point' := same_projection image bit _ point
  have coordinate' := (same_coordinate image).trans coordinate
  have afterSP : entered.reg 2 = s.reg 2 := workSP.trans (swapSP.trans sp)
  refine ⟨out, ?_⟩
  apply RoundRun.mk
  · exact ⟨swapped, worked, pair, path, rfl⟩
  · exact point'
  · exact coordinate'
  rotate_left 1
  · exact decrement.trans (congrArg (· - (1 : Addr)) count)
  · exact (final_latch_keeps _ 20 (by decide)).trans prior
  · exact lastSP.trans ((path.saved 2 (by simp [holdsWorkRegister])).trans afterSP)
  rotate_left 2
  · rw [show out.pc = _ from next, latched]
    by_cases more : 0 < i.val <;> simp only [more, if_pos, if_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    all_goals rfl
  · exact (final_latch_keeps _ 18 (by decide)).trans ((path.saved 18 (by simp [holdsWorkRegister])).trans
      ((remember_keeps swapped 18 (by decide)).trans ((pair.saved 18 (by simp [holdsWorkRegister])).trans
        (mask_keeps_destination s))))
  · intro p offSlots offStack
    have fieldOff (slot : Slot) : ¬(fieldRegion (marked.reg 2 + BitVec.ofNat 64 slot.offset)).Contains p := by
      intro inside
      obtain ⟨j, addr⟩ := disclosure_region_offset _ _ inside
      have origin : p = (s.reg 2 + BitVec.ofNat 64 slot.offset) + BitVec.ofNat 64 j.val := by
        simpa only [show marked.reg 2 = _ from sp] using addr
      have far := offSlots slot
      rw [origin, Crypto.ARM64.Imported.address_delta] at far
      have hj := j.isLt
      change j.val < 32 at hj
      have below : j.val < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt below] at far
      omega
    have earlier := pair.frame p fieldOff
    have later := path.frame p (by simpa only [afterSP] using offSlots) (by simpa only [afterSP] using offStack)
    rw [workMem] at later
    rw [show out.mem = _ from noWrite]
    exact later.trans (earlier.trans (congrArg (fun m : Arm64.Memory => m.cells p) memory))

end Crypto.X25519.Ladder.RISCV64
