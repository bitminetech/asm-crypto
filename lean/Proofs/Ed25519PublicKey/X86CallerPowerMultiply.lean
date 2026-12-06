import Proofs.Ed25519PublicKey.X86CallerPointOutput

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority move_effect)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (SpanOutside stackBase)

def powerMultiplyArgs (product : Bool) : List Instr := if product then powerProductArgs else powerSquareArgs
def powerMultiplyStart (product : Bool) : Nat := if product then 138 else 96
def powerMultiplySite (product : Bool) : Nat := if product then 151 else 111
def powerMultiplyDisp (product : Bool) : Val := 368#64 - BitVec.ofNat 64 (powerMultiplySite product + 5)
def powerMultiplyReady (product : Bool) (s : Cpu) := run (powerMultiplyArgs product) s
def powerMultiplyEntry (product : Bool) (s : Cpu) := step (seedCall (powerMultiplyDisp product)) (powerMultiplyReady product s)

structure PowerMultiplyMemoryFor (imageBytes : List (Array UInt8)) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  image : loaded imageBytes base s
  code : CodeAuthority imageBytes base auth
  mul : fieldLoaded .mul (base + 368#64) s
  mulCode : CodeAuthority (fieldImage .mul) (base + 368#64) auth
  read : FieldReadBytes auth (s.regs.get .rsp) 64
  write : FieldWriteBytes auth (s.regs.get .rsp) 64
  scratchRead : FieldReadBytes auth (s.regs.get .rsp - 80#64) 80
  scratchWrite : FieldWriteBytes auth (s.regs.get .rsp - 80#64) 80

abbrev PowerMultiplyMemory := PowerMultiplyMemoryFor powerImage

private theorem argumentsNoAccess (product : Bool) (auth : Authority) (s : Cpu) :
    observedDataGrants auth (powerMultiplyArgs product) s := by
  cases product <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private def powerArgLea (reg : GPR) : Instr :=
  ⟨.lea .q reg {base := some .rsp, disp := 32#64}, 5⟩

private theorem powerArgLea_step (s : Cpu) (reg : GPR) (live : s.ms = none) :
    step (powerArgLea reg) s =
      {s with regs := s.regs.set reg (s.regs.get .rsp + 32#64), rip := s.rip + 5#64} := by
  unfold powerArgLea
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem powerMultiplyArguments (product : Bool) (s : Cpu) (live : s.ms = none) :
    let t := powerMultiplyReady product s
    t.regs.get .rdi = s.regs.get .rsp + 32#64 ∧ t.regs.get .rsi = s.regs.get .rsp + 32#64 ∧
      t.regs.get .rdx = s.regs.get .rsp + (if product then 0#64 else 32#64) ∧
      t.regs.get .rsp = s.regs.get .rsp ∧
      t.rip = s.rip + BitVec.ofNat 64 (powerMultiplySite product - powerMultiplyStart product) ∧ t.ms = none ∧ t.mem = s.mem := by
  let first := step (powerArgLea .rdi) s
  let next := step (powerArgLea .rsi) first
  have firstState := powerArgLea_step s .rdi live
  have firstLive : first.ms = none := (congrArg Cpu.ms firstState).trans live
  have nextState := powerArgLea_step first .rsi firstLive
  have nextLive : next.ms = none := (congrArg Cpu.ms nextState).trans firstLive
  cases product
  · change let t := step (powerArgLea .rdx) next
      t.regs.get .rdi = _ ∧ t.regs.get .rsi = _ ∧ t.regs.get .rdx = _ ∧
        t.regs.get .rsp = _ ∧ t.rip = _ ∧ t.ms = _ ∧ t.mem = _
    rw [powerArgLea_step next .rdx nextLive, show next = _ from nextState, show first = _ from firstState]
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc,
      powerMultiplySite, powerMultiplyStart]
  · change let t := step (Crypto.Poly1305.X86_64.move .rdx .rsp) next
      t.regs.get .rdi = _ ∧ t.regs.get .rsi = _ ∧ t.regs.get .rdx = _ ∧
        t.regs.get .rsp = _ ∧ t.rip = _ ∧ t.ms = _ ∧ t.mem = _
    rw [move_effect _ .rdx .rsp nextLive, show next = _ from nextState, show first = _ from firstState]
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc,
      powerMultiplySite, powerMultiplyStart]

private theorem powerMultiplyArgs_keep (product : Bool) (s : Cpu) (live : s.ms = none) (r : GPR)
    (safe : r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .rdx) :
    (powerMultiplyReady product s).regs.get r = s.regs.get r := by
  let first := step (powerArgLea .rdi) s
  let mid := step (powerArgLea .rsi) first
  have firstState := powerArgLea_step s .rdi live
  have firstLive : first.ms = none := (congrArg Cpu.ms firstState).trans live
  have midState := powerArgLea_step first .rsi firstLive
  have midLive : mid.ms = none := (congrArg Cpu.ms midState).trans firstLive
  cases product
  · change (step (powerArgLea .rdx) mid).regs.get r = _
    rw [powerArgLea_step mid .rdx midLive, Regs.get_set_ne _ _ _ _ (Ne.symm safe.2.2),
      show mid = _ from midState, Regs.get_set_ne _ _ _ _ (Ne.symm safe.2.1),
      show first = _ from firstState, Regs.get_set_ne _ _ _ _ (Ne.symm safe.1)]
  · change (step (Crypto.Poly1305.X86_64.move .rdx .rsp) mid).regs.get r = _
    rw [move_effect _ .rdx .rsp midLive, Regs.get_set_ne _ _ _ _ (Ne.symm safe.2.2),
      show mid = _ from midState, Regs.get_set_ne _ _ _ _ (Ne.symm safe.2.1),
      show first = _ from firstState, Regs.get_set_ne _ _ _ _ (Ne.symm safe.1)]

private theorem powerScratchByte (sp : Val) (n j : Nat) (fit : n ≤ 80) :
    sp - BitVec.ofNat 64 n + BitVec.ofNat 64 j =
      sp - 80#64 + BitVec.ofNat 64 (80 - n + j) := by
  have distance : BitVec.ofNat 64 (80 - n) = 80#64 - BitVec.ofNat 64 n :=
    (BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) fit).symm
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, distance, BitVec.sub_eq_add_neg _ (BitVec.ofNat 64 n),
    BitVec.sub_eq_add_neg 80#64 (BitVec.ofNat 64 n), ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem powerOperandApart (sp : Val) (off : Nat) (limit : off ≤ 32) :
    SpanOutside (sp + BitVec.ofNat 64 off) (sp - 80#64) := by
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  have addr : sp + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * i.val + j.val) =
      sp - 80#64 + BitVec.ofNat 64 (80 + off + 8 * i.val + j.val) := by
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [addr, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem powerLinkApart (sp : Val) (j : Fin 8) :
    32 ≤ (sp - 8#64 + BitVec.ofNat 64 j.val - (sp + 32#64)).toNat := by
  have hj := j.isLt
  have gap : sp - 8#64 + BitVec.ofNat 64 j.val - (sp + 32#64) = 0#64 - BitVec.ofNat 64 (40 - j.val) := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [show BitVec.ofNat 64 (40 - j.val) = 40#64 - BitVec.ofNat 64 j.val from
      (BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)).symm]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
    have numerals : (-8#64 : Val) = -40#64 + 32#64 := rfl
    rw [numerals]
    ac_rfl
  rw [gap, BitVec.toNat_sub, BitVec.toNat_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 40 - j.val < 2^64)]
  omega

structure BoundPowerMultiply (image : List (Array UInt8)) (product : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  args : MachineSeedAccess pointDecode image base auth s (powerMultiplyArgs product)
  call : SeedCallPlacement image base auth (powerMultiplyReady product s) (powerMultiplySite product) (powerMultiplyDisp product)
  native : MachineSeedCallView pointDecode image base auth (powerMultiplyReady product s)
    (powerMultiplyEntry product s) (powerMultiplyDisp product)
  mul : FieldPlacement .mul (base + 368#64) auth (powerMultiplyEntry product s)
  result : FieldResult .mul (powerMultiplyEntry product s)
    (Crypto.ChaCha20.X86_64.execute (fieldOperations .mul) (powerMultiplyEntry product s))

abbrev CallerPowerMultiply := BoundPowerMultiply powerImage

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem callerPowerMultiply_fromCheckedText {image product base auth s}
    (input : PowerMultiplyMemoryFor image base auth s)
    (decoded : checkedFragment pointDecode image (powerMultiplyStart product) (powerMultiplyArgs product) = true)
    (callDecoded : Crypto.X86_64.FieldReplay.decodeAt pointDecode image (powerMultiplySite product) =
      some (seedCall (powerMultiplyDisp product)))
    (within : powerMultiplySite product + 5 < Crypto.Keccak256.byteLength image)
    (pc : s.rip = base + BitVec.ofNat 64 (powerMultiplyStart product)) (live : s.ms = none) :
    BoundPowerMultiply image product base auth s := by
  let ready := powerMultiplyReady product s
  let entered := powerMultiplyEntry product s
  let target := base + 368#64
  have argView := powerMultiplyArguments product s live
  have initial := fragmentPlacement_fromText (off := powerMultiplyStart product)
    (decoder := pointDecode) (image := image) (code := powerMultiplyArgs product)
    decoded pc input.image input.code (argumentsNoAccess product auth s) argView.2.2.2.2.2.1
  have readyPC : ready.rip = base + BitVec.ofNat 64 (powerMultiplySite product) := by
    rw [show ready.rip = _ from argView.2.2.2.2.1, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases product <;> rfl
  have jump : ready.rip + 5#64 + powerMultiplyDisp product = target := by
    rw [readyPC, BitVec.add_assoc base, ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add,
      BitVec.add_assoc, powerMultiplyDisp, BitVec.add_comm (BitVec.ofNat 64 (powerMultiplySite product + 5)),
      BitVec.sub_add_cancel]
  have branchStack : FieldWriteBytes auth (s.regs.get .rsp - 8#64) 8 := by
    intro j fit
    rw [powerScratchByte _ 8 j (by decide)]
    exact input.scratchWrite (72 + j) (by omega)
  have knownTarget : canonical target = true := by
    simpa only [BitVec.add_zero] using (input.mulCode.code 0 (by decide +kernel)).1
  have branch : SeedCallPlacement image base auth ready (powerMultiplySite product) (powerMultiplyDisp product) := by
    refine ⟨readyPC, fragment_keepsText initial input.code input.image, argView.2.2.2.2.2.1, ⟨?_, ?_⟩, jump.symm ▸ knownTarget⟩
    · rintro p ⟨j, fit, eq⟩
      change j < 5 at fit
      subst p
      rw [readyPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact input.code.code _ (by omega)
    · intro event seen p region
      unfold seedCallAccess at seen
      rw [List.mem_singleton] at seen
      subst event
      obtain ⟨j, fit, eq⟩ := region
      change j < 8 at fit
      subst p
      rw [show ready.regs.get .rsp = _ from argView.2.2.2.1]
      exact branchStack j fit
  have native : MachineSeedCallView pointDecode image base auth ready entered (powerMultiplyDisp product) :=
    machineSeedCall_replays pointDecode image base auth _ _ _ (by cases product <;> decide)
      callDecoded branch
  have values := call_operands ready (powerMultiplyDisp product) branch.live branch.canonical
  have dst : entered.regs.get .rdi = s.regs.get .rsp + 32#64 := values.1.trans argView.1
  have left : entered.regs.get .rsi = s.regs.get .rsp + 32#64 := values.2.1.trans argView.2.1
  have right : entered.regs.get .rdx = s.regs.get .rsp + (if product then 0#64 else 32#64) :=
    values.2.2.1.trans argView.2.2.1
  have sp : entered.regs.get .rsp = s.regs.get .rsp - 8#64 :=
    native.stack.trans (congrArg (· - 8#64) argView.2.2.2.1)
  have ret : FieldReturn entered := by
    refine ⟨?_, ?_⟩
    · rw [show entered.mem.readSize .q (entered.regs.get .rsp) = _ from native.returnWord, readyPC,
        BitVec.add_assoc, ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add]
      exact (input.code.code _ within).1
    · intro j; rw [sp, dst]; exact powerLinkApart _ j
  have frame : stackBase entered = s.regs.get .rsp - 80#64 := by
    rw [stackBase, sp, BitVec.sub_sub]
    rfl
  have operandValues : ready.mem = s.mem := argView.2.2.2.2.2.2
  have mem : entered.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (ready.rip + 5#64) := by
    rw [show entered.mem = _ from values.2.2.2.2.2, operandValues, argView.2.2.2.1]
  have loadedLeaf : fieldLoaded .mul target entered := by
    rw [nativeLoaded]
    have original := input.mul
    rw [nativeLoaded] at original
    intro j fit
    let p := target + BitVec.ofNat 64 j
    have outside : 8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat := by
      by_contra! inside
      have eq : (s.regs.get .rsp - 8#64) + BitVec.ofNat 64 (p - (s.regs.get .rsp - 8#64)).toNat = p :=
        Crypto.ARM64.Imported.address_reconstruct _ _
      have notWritable := input.mulCode.separate p (input.mulCode.code j fit).2
      exact notWritable (eq ▸ (branchStack _ inside).2)
    change UInt8.ofBitVec (entered.mem.read p) = _
    rw [mem, Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ outside]
    exact original j fit
  have readAt (off : Nat) (fit : off + 32 ≤ 64) : FieldReadBytes auth (s.regs.get .rsp + BitVec.ofNat 64 off) 32 := by
    intro j jFit; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact input.read (off + j) (by omega)
  have place : FieldPlacement .mul target auth entered := fieldCall_fromMemory ⟨loadedLeaf, input.mulCode, native.pc.trans jump,
    native.live, by rw [left]; exact readAt 32 (by decide), by rw [right]; cases product <;> first | exact readAt 32 (by decide) | exact readAt 0 (by decide),
    by rw [dst]; intro j fit; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact input.write (32 + j) (by omega),
    by rw [sp]; intro j fit; rw [powerScratchByte _ 8 j (by decide)]; exact input.scratchRead (72 + j) (by omega),
    ret.target, ret.outside, fun _ => by rw [frame]; exact fun j fit => input.scratchRead j (by omega),
    fun _ => by rw [frame]; exact fun j fit => input.scratchWrite j (by omega),
    fun _ => by rw [left, frame]; exact powerOperandApart _ 32 (by decide),
    fun _ => by rw [right, frame]; cases product <;> first | exact powerOperandApart _ 32 (by decide) | exact powerOperandApart _ 0 (by decide)⟩
  exact ⟨initial, branch, native, place, field_result place ret⟩

theorem callerPowerMultiply_fromMemory {product base auth s} (input : PowerMultiplyMemory base auth s)
    (pc : s.rip = base + BitVec.ofNat 64 (powerMultiplyStart product)) (live : s.ms = none) :
    CallerPowerMultiply product base auth s :=
  callerPowerMultiply_fromCheckedText input (by cases product <;> decide +kernel)
    (by cases product <;> decide +kernel) (by cases product <;> decide +kernel) pc live

theorem callerPowerMultiply_keeps {image product base auth s} (mul : BoundPowerMultiply image product base auth s)
    (live : s.ms = none) (i : Fin 6) :
    (Crypto.ChaCha20.X86_64.execute (fieldOperations .mul) (powerMultiplyEntry product s)).regs.get
      (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i) := by
  let r := Crypto.X86_64.savedReg i
  have safe : ∀ i : Fin 6, Crypto.X86_64.savedReg i ≠ .rsp ∧ Crypto.X86_64.savedReg i ≠ .rdi ∧
      Crypto.X86_64.savedReg i ≠ .rsi ∧ Crypto.X86_64.savedReg i ≠ .rdx := by
    decide +kernel
  exact (mul.result.regs i).trans
    ((pushed_preserves (powerMultiplyReady product s) (powerMultiplyDisp product) mul.call.live mul.call.canonical r
      (safe i).1).trans (powerMultiplyArgs_keep product s live r (safe i).2))

end Crypto.Ed25519.PublicKey.X86_64
