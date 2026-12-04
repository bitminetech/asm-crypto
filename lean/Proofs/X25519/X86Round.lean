import Proofs.X25519.X86WorkChain
import Proofs.X25519.X86RoundControl
import Proofs.X25519.LadderFunctional

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event savedReg byteView)
open Crypto.X25519Cswap (maskWord)
open Crypto.X25519.Ladder.ARM64 (exchangeSlots)
open Crypto.X25519.Invert.X86_64 (decrement)

theorem WorkReady.same_state {base : Val} {authority : Authority} {s t : Cpu}
    (started : WorkReady base authority s) (mem : t.mem = s.mem)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (live : t.ms = none) :
    WorkReady base authority t := by
  have code {bytes : List (Array UInt8)} {addr : Val}
      (loaded : Crypto.Poly1305.X86_64.loaded bytes addr s) :
      Crypto.Poly1305.X86_64.loaded bytes addr t := by
    simpa only [Crypto.Poly1305.X86_64.loaded, mem] using loaded
  exact ⟨⟨code started.images.top, started.images.topRights,
    fun job => code (started.images.bodies job), started.images.bodyRights,
    code started.images.swap, started.images.swapRights⟩, sp.symm ▸ started.stack, live⟩

theorem FieldImage.native_swaps (before : FieldImage) (swap : Bool) :
    exchangeSlots (exchangeSlots before .x2 .x3 swap) .z2 .z3 swap = before.swap swap := by
  funext slot
  cases swap <;> cases slot <;> simp (config := {decide := true}) [exchangeSlots, FieldImage.store, FieldImage.swap]

structure SwapPair (base : Val) (authority : Authority) (i j : Fin 24) (swap : Bool) (s out : Cpu) : Prop where
  calls : ∃ middle,
    SwapCall base i .x2 .x3 swap s middle ∧ SwapCall base j .z2 .z3 swap middle out ∧
    (∃ events, Crypto.Poly1305.X86_64.Replay Crypto.X25519Cswap.X86_64.instructions
      (swapAddress base) authority (called i s) Crypto.X25519Cswap.X86_64.code events middle) ∧
    (∃ events, Crypto.Poly1305.X86_64.Replay Crypto.X25519Cswap.X86_64.instructions
      (swapAddress base) authority (called j middle) Crypto.X25519Cswap.X86_64.code events out)
  granted : WorkReady base authority out
  pc : out.rip = base + BitVec.ofNat 64 (callOffset j) + 5#64
  sp : out.regs.get .rsp = s.regs.get .rsp
  saved : ∀ r : Fin 6, out.regs.get (savedReg r) = s.regs.get (savedReg r)
  values : fieldImage out = (fieldImage s).swap swap

theorem swap_pair {base : Val} {authority : Authority} {s : Cpu} (i j : Fin 24) (swap : Bool)
    (planX : argumentsAt i = ⟨.cswap, [.x2, .x3], true⟩)
    (planZ : argumentsAt j = ⟨.cswap, [.z2, .z3], true⟩)
    (adjacent : callOffset i + 5 = prepareOffset j)
    (pc : s.rip = base + BitVec.ofNat 64 (prepareOffset i))
    (ready : WorkReady base authority s) (mask : s.regs.get .rbx = maskWord swap) :
    ∃ out, SwapPair base authority i j swap s out := by
  obtain ⟨one, firstBody⟩ := invoke_swap_checked i .x2 .x3 swap planX (by decide) pc ready mask
  have nextPC : (execute Crypto.X25519Cswap.X86_64.code (called i s)).rip =
      base + BitVec.ofNat 64 (prepareOffset j) := by
    rw [one.pc, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]
  have nextMask : (execute Crypto.X25519Cswap.X86_64.code (called i s)).regs.get .rbx = maskWord swap :=
    (one.saved 0).trans mask
  obtain ⟨two, secondBody⟩ := invoke_swap_checked j .z2 .z3 swap planZ (by decide) nextPC (one.ready ready) nextMask
  refine ⟨_, ⟨⟨_, one, two, firstBody, secondBody⟩, two.ready (one.ready ready), two.pc, two.sp.trans one.sp, ?_, ?_⟩⟩
  · intro r
    exact (two.saved r).trans (one.saved r)
  · rw [two.values, one.values, FieldImage.native_swaps]

theorem SwapPair.cells {base : Val} {authority : Authority} {i j : Fin 24} {swap : Bool} {s out : Cpu}
    (run : SwapPair base authority i j swap s out) (p : Val)
    (fields : ∀ slot : Slot, 32 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 slot.offset)).toNat)
    (stack : 80 ≤ (p - (s.regs.get .rsp - 80#64)).toNat) :
    (byteView out.mem).cells p = (byteView s.mem).cells p := by
  obtain ⟨_, one, two, _, _⟩ := run.calls
  exact (two.cells p (by simpa only [one.sp] using fields) (by simpa only [one.sp] using stack)).trans
    (one.cells p fields stack)

private theorem round_swaps {base : Val} {authority : Authority} {s : Cpu} (swap : Bool)
    (pc : s.rip = base + 261#64) (ready : WorkReady base authority s) (mask : s.regs.get .rbx = maskWord swap) :
    ∃ out, SwapPair base authority 0 1 swap s out :=
  swap_pair 0 1 swap rfl rfl rfl pc ready mask

private theorem field_chain {base : Val} {authority : Authority} {s : Cpu} {initial : FieldImage}
    (previous bit : Bool) (selected : fieldImage s = initial.swap (previous != bit))
    (pc : s.rip = base + BitVec.ofNat 64 (fieldPC 0)) (ready : WorkReady base authority s) :
    ∃ out, WorkCalls base authority 0 18 s out ∧ WorkReady base authority out ∧
      out.rip = base + 799#64 ∧ project (fieldImage out).residues bit =
      ladderStep (initial.residues .u) bit (project initial.residues previous) ∧
      (fieldImage out).residues .u = initial.residues .u := by
  obtain ⟨out, worked, resource, endPC⟩ := run_work_chain 18 0 (by decide) s pc ready
  have trace := worked.fields
  have exactList : (workSchedule.drop 0).take 18 = workSchedule := by rfl
  rw [exactList, selected] at trace
  have math := trace.ladder_step
  exact ⟨out, worked, resource, endPC, math.1, math.2⟩

structure RoundRun (base : Val) (authority : Authority) (s out : Cpu) (scalar : Nat)
    (i : Fin 255) (previous : Bool) : Prop where
  parts : ∃ swapped worked,
    SwapPair base authority 0 1 (previous != scalar.testBit i.val) (execute swapMaskCode s) swapped ∧
    WorkCalls base authority 0 18 (step rememberBit swapped) worked ∧
    out = step continueRound (step decrement worked)
  points : project (fieldImage out).residues (scalar.testBit i.val) =
    ladderStep ((fieldImage s).residues .u) (scalar.testBit i.val) (project (fieldImage s).residues previous)
  u : (fieldImage out).residues .u = (fieldImage s).residues .u
  pc : out.rip = base + (if 0 < i.val then 231#64 else 809#64)
  count : out.regs.get .r12 = BitVec.ofNat 64 i.val - 1#64
  previousBit : out.regs.get .r13 = BitVec.ofNat 64 (scalar.testBit i.val).toNat
  sp : out.regs.get .rsp = s.regs.get .rsp
  destination : out.regs.get .rbp = s.regs.get .rbp
  cells : ∀ p : Val,
    (∀ slot : Slot, 32 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 slot.offset)).toNat) →
    80 ≤ (p - (s.regs.get .rsp - 80#64)).toNat → (byteView out.mem).cells p = (byteView s.mem).cells p
  ready : WorkReady base authority out

private theorem project_same {out worked : Cpu} (same : fieldImage out = fieldImage worked)
    (bit : Bool) (value : LadderState)
    (point : project (fieldImage worked).residues bit = value) :
    project (fieldImage out).residues bit = value := by
  rwa [same]

private theorem coordinate_same {out worked : Cpu} (same : fieldImage out = fieldImage worked) :
    (fieldImage out).residues .u = (fieldImage worked).residues .u :=
  congrArg (fun fields : FieldImage => fields.residues .u) same

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem run_round {base : Val} {authority : Authority} {s : Cpu} (scalar : Nat) (i : Fin 255) (previous : Bool)
    (pc : s.rip = base + 231#64) (ready : WorkReady base authority s)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (old : s.regs.get .r13 = BitVec.ofNat 64 previous.toNat)
    (word : s.readMem .q (limbAddress s i.val) = scalarLimb scalar (i.val / 64)) :
    ∃ out, RoundRun base authority s out scalar i previous := by
  let masked := execute swapMaskCode s
  let bit := scalar.testBit i.val
  obtain ⟨mask, newBit, maskSp, maskMem, maskLive, maskPC⟩ := swap_mask_effect s ready.live scalar i previous counter old word
  have maskedReady := ready.same_state maskMem maskSp maskLive
  have atSwap : masked.rip = base + 261#64 := by
    rw [show masked.rip = s.rip + 30 from maskPC, pc, BitVec.add_assoc]
    rfl
  obtain ⟨swapped, pair⟩ := round_swaps (previous != bit) atSwap maskedReady mask
  let remembered := step rememberBit swapped
  have set := remember_effect swapped pair.granted.live
  have rememberMem : remembered.mem = swapped.mem := by
    change (step rememberBit swapped).mem = _
    rw [set]
  have rememberSp : remembered.regs.get .rsp = swapped.regs.get .rsp := by
    change (step rememberBit swapped).regs.get .rsp = _
    rw [set, Regs.get_set_ne _ _ _ _ (by decide)]
  have rememberLive : remembered.ms = none := (congrArg Cpu.ms set).trans pair.granted.live
  have rememberedReady := pair.granted.same_state rememberMem rememberSp rememberLive
  have atFields : remembered.rip = base + BitVec.ofNat 64 (fieldPC 0) := by
    change (step rememberBit swapped).rip = _
    rw [set, pair.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have selected : fieldImage remembered = (fieldImage s).swap (previous != bit) := by
    unfold fieldImage
    rw [rememberSp, rememberMem]
    change fieldImage swapped = _
    rw [pair.values]
    unfold fieldImage
    rw [show masked.mem = s.mem from maskMem, show masked.regs.get .rsp = s.regs.get .rsp from maskSp]
  obtain ⟨worked, operations, resources, lastPC, points, u⟩ :=
    field_chain previous bit selected atFields rememberedReady
  have n : worked.regs.get .r12 = BitVec.ofNat 64 i.val := by
    rw [operations.keeps_saved .r12 (by simp)]
    change (step rememberBit swapped).regs.get .r12 = _
    rw [set, Regs.get_set_ne _ _ _ _ (by decide)]
    exact (pair.saved 2).trans ((swap_mask_keeps s ready.live scalar i counter word .r12 (.inl rfl)).trans counter)
  have target : canonical (worked.rip - 568#64) = true := by
    rw [lastPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have fetched := (ready.images.topRights.code 231 (by decide +kernel)).1
    exact fetched
  obtain ⟨endPC, endRegs, endMem, endLive⟩ := latch_effect worked i resources.live n target
  let out := step continueRound (step decrement worked)
  have endSp : out.regs.get .rsp = worked.regs.get .rsp := by
    change out.regs = _ at endRegs
    rw [endRegs, Regs.get_set_ne _ _ _ _ (by decide)]
  have keepMove (r : GPR) (neq : r ≠ .r13) : remembered.regs.get r = swapped.regs.get r := by
    change (step rememberBit swapped).regs.get r = _
    rw [set, Regs.get_set_ne _ _ _ _ (Ne.symm neq)]
  have selectedBit : worked.regs.get .r13 = BitVec.ofNat 64 bit.toNat := by
    rw [operations.keeps_saved .r13 (by simp)]
    change (step rememberBit swapped).regs.get .r13 = _
    rw [set, Regs.get_set_same]
    exact (pair.saved 4).trans newBit
  have sameSp := operations.stack.trans (rememberSp.trans (pair.sp.trans maskSp))
  have image : fieldImage out = fieldImage worked := by unfold fieldImage; rw [endSp, endMem]
  have finalPoints := project_same image bit _ points
  have finalU := (coordinate_same image).trans u
  have finalResources := resources.same_state endMem endSp endLive
  refine ⟨out, ?_⟩
  apply RoundRun.mk
  · exact ⟨swapped, worked, pair, operations, rfl⟩
  · exact finalPoints
  · exact finalU
  rotate_left 3
  · exact endSp.trans sameSp
  rotate_left 2
  · exact finalResources
  · rw [endPC, lastPC]
    by_cases more : 0 < i.val <;> simp only [more, if_pos, if_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    all_goals rfl
  · rw [endRegs, Regs.get_set_same, n]
  · rw [endRegs, Regs.get_set_ne _ _ _ _ (by decide)]
    exact selectedBit
  · rw [endRegs, Regs.get_set_ne _ _ _ _ (by decide), operations.keeps_saved .rbp (by simp),
      keepMove .rbp (by decide)]
    exact (pair.saved 1).trans (swap_mask_keeps s ready.live scalar i counter word .rbp (.inr rfl))
  · intro p fields scratch
    have swapSp : swapped.regs.get .rsp = s.regs.get .rsp := pair.sp.trans maskSp
    have beforeWork : remembered.regs.get .rsp = s.regs.get .rsp := rememberSp.trans swapSp
    have maskedSp : masked.regs.get .rsp = s.regs.get .rsp := maskSp
    have afterSwap := pair.cells p (by simpa only [maskedSp] using fields) (by simpa only [maskedSp] using scratch)
    have afterWork := operations.keeps_cells p (by simpa only [beforeWork] using fields)
      (by simpa only [beforeWork] using scratch)
    change out.mem = worked.mem at endMem
    rw [rememberMem] at afterWork
    rw [endMem]
    exact afterWork.trans (afterSwap.trans (congrArg (fun m : Mem => (byteView m).cells p) maskMem))

end Crypto.X25519.Ladder.X86_64
