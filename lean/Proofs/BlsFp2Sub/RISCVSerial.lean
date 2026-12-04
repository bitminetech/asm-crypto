import Proofs.BlsFp2Sub.RISCVEntry
import Proofs.BlsFp2Add.MemoryFrame
import Proofs.BlsFp2Add.ARMEqual
import Proofs.BlsFpSub.RISCVPath
import Proofs.BlsFp2Sub.Limbs
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsFp2Sub.RISCV64

open Crypto.Baseline (Region)
open Crypto.BlsFp2Add.RISCV64 (reservedMemory lowerSetup lower_setup upperSetup upper_setup)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.RISCV64 (CPU Reg Memory)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add (read_words_after_disjoint_writes)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index aligned_link)
open Crypto.Poly1305.RISCV64 (callerLeave savedBase frameSlotAddress savedOffset
  caller_return_stack caller_return_slot caller_return_memory caller_return_pc)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core run_keeps_register)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

abbrev leafCode := Crypto.BlsFpSub.RISCV64.code
abbrev leafConstant := Crypto.BlsFpSub.RISCV64.constantAddr
abbrev writeCoefficient := Crypto.BlsFpNeg.ARM64.writeWords

def readCoefficients (m : Memory) (p : Word) : Coefficients :=
  ⟨readLimbs m p, readLimbs m (p + 48#64)⟩

def destination (s : CPU) : Region := ⟨s.reg 10#5, 96⟩
def left (s : CPU) : Region := ⟨s.reg 11#5, 96⟩
def right (s : CPU) : Region := ⟨s.reg 12#5, 96⟩
def constants (s : CPU) : Region := ⟨leafConstant (calleeAddr s), 48⟩
def stack (s : CPU) : Region := ⟨savedBase s, 112⟩

structure Boundary (s : CPU) : Prop where
  even : s.pc.toNat % 2 = 0
  linked : (s.reg 1#5).toNat % 2 = 0
  dstValid : (destination s).Valid
  leftValid : (left s).Valid
  rightValid : (right s).Valid
  tableValid : (constants s).Valid
  stackValid : (stack s).Valid
  stackLeft : (stack s).Disjoint (left s)
  stackRight : (stack s).Disjoint (right s)
  stackOutput : (stack s).Disjoint (destination s)
  stackPool : (stack s).Disjoint (constants s)
  dstPool : (destination s).Disjoint (constants s)
  aliasLeft : (destination s).base = (left s).base ∨ (destination s).Disjoint (left s)
  aliasRight : (destination s).base = (right s).base ∨ (destination s).Disjoint (right s)
  canonicalLeft : (readCoefficients s.mem (left s).base).canonical
  canonicalRight : (readCoefficients s.mem (right s).base).canonical
  modulus : readLimbs s.mem (constants s).base = modulusWords

def subtracted (s : CPU) : Coefficients :=
  subtractCoefficients (readCoefficients s.mem (left s).base) (readCoefficients s.mem (right s).base)

def firstCall (s : CPU) : CPU := dispatch false (lowerSetup s)
def afterFirst (s : CPU) : CPU := runDecoded leafCode (firstCall s)
def lastCall (s : CPU) : CPU := dispatch true (upperSetup (afterFirst s))
def afterLast (s : CPU) : CPU := runDecoded leafCode (lastCall s)
def execute (s : CPU) : CPU := runDecoded ((callerLeave 0).map .core) (afterLast s)

private theorem read_layout (m : Memory) (p : Word) : readLimbs m p = readWords m p := rfl

private theorem after_stack (s : CPU) (r : Region) (o : Nat) (bounds : o + 48 ≤ r.bytes)
    (frame : (stack s).Valid) (region : r.Valid) (separate : (stack s).Disjoint r) :
    readLimbs (reservedMemory s) (r.base + BitVec.ofNat 64 o) =
      readLimbs s.mem (r.base + BitVec.ofNat 64 o) := by
  simp only [read_layout]
  exact read_words_after_disjoint_writes s.mem (stack s) r _ 13 (by change 104 ≤ 112; decide) frame region separate o bounds

private theorem lower_even (s : CPU) (e : s.pc.toNat % 2 = 0) (n : Nat) (even : n % 2 = 0) :
    (s.pc + BitVec.ofNat 64 n).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private def leafKeeps (r : Reg) : Bool := [2#5, 9#5, 18#5, 19#5].contains r

private theorem leaf_keeps (s : CPU) (r : Reg) (kept : leafKeeps r = true) :
    (runDecoded leafCode s).reg r = s.reg r := by
  have checked : leafCode.all (fun op => op.registerTarget.all (fun q => !(leafKeeps q))) = true := by decide +kernel
  apply run_keeps_register
  intro op member hit
  have good := List.all_eq_true.mp checked op member
  rw [hit] at good
  simp [kept] at good

structure FirstResult (s : CPU) : Prop where
  mem : (afterFirst s).mem = writeCoefficient (reservedMemory s) (destination s).base (subtracted s).c0
  pc : (afterFirst s).pc = s.pc + 44#64
  stack : (afterFirst s).reg 2#5 = (stack s).base
  dst : (afterFirst s).reg 9#5 = (destination s).base
  left : (afterFirst s).reg 18#5 = (left s).base
  right : (afterFirst s).reg 19#5 = (right s).base

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem first_effect (s : CPU) (boundary : Boundary s) : FirstResult s := by
  let pre := lowerSetup s
  let call := firstCall s
  have setup := lower_setup s
  have toLeaf : call.pc = calleeAddr s := dispatch_target s false pre setup.pc
  have memory : call.mem = reservedMemory s := (dispatch_mem false pre).trans setup.mem
  have dst : call.reg 10#5 = (destination s).base := (dispatch_reg false pre 10#5 (by decide)).trans setup.dst
  have leftPtr : call.reg 11#5 = (left s).base := (dispatch_reg false pre 11#5 (by decide)).trans setup.left
  have rightPtr : call.reg 12#5 = (right s).base := (dispatch_reg false pre 12#5 (by decide)).trans setup.right
  have leftRead : readLimbs call.mem (call.reg 11#5) = (readCoefficients s.mem (left s).base).c0 := by
    rw [memory, leftPtr]
    have eq := after_stack s (left s) 0 (by change 48 ≤ 96; decide) boundary.stackValid boundary.leftValid boundary.stackLeft
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using eq
  have rightRead : readLimbs call.mem (call.reg 12#5) = (readCoefficients s.mem (right s).base).c0 := by
    rw [memory, rightPtr]
    have eq := after_stack s (right s) 0 (by change 48 ≤ 96; decide) boundary.stackValid boundary.rightValid boundary.stackRight
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using eq
  have tableRead : readLimbs call.mem (leafConstant call.pc) = modulusWords := by
    rw [toLeaf, memory]
    have eq := after_stack s (constants s) 0 (by change 48 ≤ 48; decide) boundary.stackValid boundary.tableValid boundary.stackPool
    change readLimbs (reservedMemory s) (constants s).base = _
    rw [show readLimbs (reservedMemory s) (constants s).base = readLimbs s.mem (constants s).base by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using eq]
    exact boundary.modulus
  have returnLink : call.reg 1#5 = s.pc + 44#64 := by
    change (dispatch false pre).reg 1#5 = _
    rw [dispatch_link, setup.pc, BitVec.add_assoc]
    rfl
  have effect := Crypto.BlsFpSub.RISCV64.serial_effect call tableRead
  rw [← Crypto.BlsFpSub.RISCV64.execute_lift Crypto.BlsFpSub.RISCV64.program call] at effect
  obtain ⟨wrote, ret, _⟩ := effect
  change (runDecoded leafCode call).mem = _ at wrote
  change (runDecoded leafCode call).pc = _ at ret
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (runDecoded leafCode call).mem = _
    rw [wrote, leftRead, rightRead, memory, dst]
    rfl
  · change (runDecoded leafCode call).pc = _
    rw [ret, returnLink]
    exact aligned_link _ (lower_even s boundary.even 44 (by decide))
  · exact (leaf_keeps call 2#5 (by decide)).trans ((dispatch_reg false pre 2#5 (by decide)).trans setup.sp)
  · exact (leaf_keeps call 9#5 (by decide)).trans ((dispatch_reg false pre 9#5 (by decide)).trans setup.dstSaved)
  · exact (leaf_keeps call 18#5 (by decide)).trans ((dispatch_reg false pre 18#5 (by decide)).trans setup.leftSaved)
  · exact (leaf_keeps call 19#5 (by decide)).trans ((dispatch_reg false pre 19#5 (by decide)).trans setup.rightSaved)


def firstMemory (s : CPU) : Memory :=
  writeCoefficient (reservedMemory s) (destination s).base (subtracted s).c0

def resultMemory (s : CPU) : Memory :=
  writeCoefficient (firstMemory s) ((destination s).base + 48#64) (subtracted s).c1

structure LastResult (s : CPU) : Prop where
  mem : (afterLast s).mem = resultMemory s
  pc : (afterLast s).pc = s.pc + 60#64
  stack : (afterLast s).reg 2#5 = (stack s).base

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem last_effect (s : CPU) (boundary : Boundary s) : LastResult s := by
  let pre := upperSetup (afterFirst s)
  let call := lastCall s
  have first := first_effect s boundary
  obtain ⟨sameMem, next, sameSP, nextDst, nextLeft, nextRight⟩ := upper_setup (afterFirst s)
  have site : pre.pc = s.pc + 56#64 := by
    rw [next, first.pc, BitVec.add_assoc]
    rfl
  have toLeaf : call.pc = calleeAddr s := dispatch_target s true pre site
  have memory : call.mem = firstMemory s := (dispatch_mem true pre).trans (sameMem.trans first.mem)
  have dst : call.reg 10#5 = (destination s).base + 48#64 :=
    (dispatch_reg true pre 10#5 (by decide)).trans (nextDst.trans (congrArg (· + 48#64) first.dst))
  have leftPtr : call.reg 11#5 = (left s).base + 48#64 :=
    (dispatch_reg true pre 11#5 (by decide)).trans (nextLeft.trans (congrArg (· + 48#64) first.left))
  have rightPtr : call.reg 12#5 = (right s).base + 48#64 :=
    (dispatch_reg true pre 12#5 (by decide)).trans (nextRight.trans (congrArg (· + 48#64) first.right))
  have leftRead : readLimbs call.mem (call.reg 11#5) = (readCoefficients s.mem (left s).base).c1 := by
    rw [memory, leftPtr]
    have unchanged := Crypto.BlsFp2Add.ARM64.original_words (reservedMemory s) (destination s).base
      ((left s).base + 48#64) (subtracted s).c0
      (Crypto.BlsFp2Add.ARM64.high_outside _ _ boundary.dstValid boundary.leftValid boundary.aliasLeft)
    change readLimbs (firstMemory s) ((left s).base + 48#64) = readLimbs s.mem ((left s).base + 48#64)
    calc
      _ = readLimbs (reservedMemory s) ((left s).base + 48#64) := by
        simpa only [read_layout] using unchanged
      _ = _ := after_stack s (left s) 48 (by change 96 ≤ 96; decide) boundary.stackValid boundary.leftValid boundary.stackLeft
  have rightRead : readLimbs call.mem (call.reg 12#5) = (readCoefficients s.mem (right s).base).c1 := by
    rw [memory, rightPtr]
    have unchanged := Crypto.BlsFp2Add.ARM64.original_words (reservedMemory s) (destination s).base
      ((right s).base + 48#64) (subtracted s).c0
      (Crypto.BlsFp2Add.ARM64.high_outside _ _ boundary.dstValid boundary.rightValid boundary.aliasRight)
    change readLimbs (firstMemory s) ((right s).base + 48#64) = readLimbs s.mem ((right s).base + 48#64)
    calc
      _ = readLimbs (reservedMemory s) ((right s).base + 48#64) := by
        simpa only [read_layout] using unchanged
      _ = _ := after_stack s (right s) 48 (by change 96 ≤ 96; decide) boundary.stackValid boundary.rightValid boundary.stackRight
  have tableRead : readLimbs call.mem (leafConstant call.pc) = modulusWords := by
    rw [toLeaf, memory]
    change readLimbs (firstMemory s) (constants s).base = _
    have unchanged := read_words_after_disjoint_writes (reservedMemory s) (destination s) (constants s)
      (Crypto.BlsFpNeg.ARM64.nthWord (subtracted s).c0) 6 (by change 48 ≤ 96; decide)
      boundary.dstValid boundary.tableValid boundary.dstPool 0 (by change 48 ≤ 48; decide)
    have look := after_stack s (constants s) 0 (by change 48 ≤ 48; decide)
      boundary.stackValid boundary.tableValid boundary.stackPool
    simp only [BitVec.add_zero] at unchanged look
    have bridge : readLimbs (firstMemory s) (constants s).base = readLimbs (reservedMemory s) (constants s).base :=
      by simpa only [read_layout] using unchanged
    exact bridge.trans (look.trans boundary.modulus)
  have returnLink : call.reg 1#5 = s.pc + 60#64 := by
    change (dispatch true pre).reg 1#5 = _
    rw [dispatch_link, site, BitVec.add_assoc]
    rfl
  have effect := Crypto.BlsFpSub.RISCV64.serial_effect call tableRead
  rw [← Crypto.BlsFpSub.RISCV64.execute_lift Crypto.BlsFpSub.RISCV64.program call] at effect
  obtain ⟨wrote, ret, _⟩ := effect
  change (runDecoded leafCode call).mem = _ at wrote
  change (runDecoded leafCode call).pc = _ at ret
  refine ⟨?_, ?_, ?_⟩
  · change (runDecoded leafCode call).mem = _
    rw [wrote, leftRead, rightRead, memory, dst]
    rfl
  · change (runDecoded leafCode call).pc = _
    rw [ret, returnLink]
    exact aligned_link _ (lower_even s boundary.even 60 (by decide))
  · exact (leaf_keeps call 2#5 (by decide)).trans
      ((dispatch_reg true pre 2#5 (by decide)).trans (sameSP.trans first.stack))


theorem high_distance {p base : Word} (distance : 96 ≤ (p - base).toNat) :
    48 ≤ (p - (base + 48#64)).toNat := by
  rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  change 48 ≤ (2 ^ 64 - 48 + (p - base).toNat) % 2 ^ 64
  have bound := (p - base).isLt
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem saved_word (s : CPU) (boundary : Boundary s) (i : Fin 13) :
    (resultMemory s).read64 ((stack s).base + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  have stillThere :
      (resultMemory s).read64 ((stack s).base + BitVec.ofNat 64 (8 * i.val)) =
        (reservedMemory s).read64 ((stack s).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    let addr := (stack s).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have held : (stack s).Contains addr := by
      rw [show addr = (stack s).base + BitVec.ofNat 64 (8 * i.val + j.val) by
        simp only [addr, BitVec.add_assoc, BitVec.ofNat_add]]
      apply caller_region_contains_offset _ boundary.stackValid
      change 8 * i.val + j.val < 112
      have iFit := i.isLt
      have jFit := j.isLt
      omega
    have distance : 96 ≤ (addr - (destination s).base).toNat :=
      caller_outside_delta _ boundary.dstValid addr (fun inside => boundary.stackOutput _ ⟨held, inside⟩)
    have hi : (resultMemory s).cells addr = (firstMemory s).cells addr :=
      writeWords_outside (firstMemory s) ((destination s).base + 48#64)
        (nthWord (subtracted s).c1) 6 addr (high_distance distance)
    have lo : (firstMemory s).cells addr = (reservedMemory s).cells addr :=
      writeWords_outside (reservedMemory s) (destination s).base (nthWord (subtracted s).c0)
        6 addr (Nat.le_trans (by decide : 48 ≤ 96) distance)
    exact hi.trans lo
  exact stillThere.trans (writeWords_word _ _ _ 13 i.val i.isLt (by decide))

structure Outcome (s out : CPU) : Prop where
  memory : out.mem = resultMemory s
  pc : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  restored : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
theorem serial (s : CPU) (boundary : Boundary s) : Outcome s (execute s) := by
  let body := afterLast s
  have last := last_effect s boundary
  have epilogue : execute s = Crypto.Poly1305.RISCV64.execute (callerLeave 0) body :=
    run_core (callerLeave 0) body
  rw [epilogue]
  refine ⟨(caller_return_memory 0 body).trans last.mem, ?_, ?_, ?_⟩
  · rw [caller_return_pc, last.stack]
    have zero : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [zero, BitVec.add_zero]
    have link := saved_word s boundary 0
    have clear : (resultMemory s).read64 (stack s).base = s.reg 1#5 := by
      simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 13).val) = 0#64 from rfl, BitVec.add_zero] using link
    change body.mem.read64 (stack s).base &&& ~~~(1#64) = _
    rw [last.mem, clear]
    exact aligned_link _ boundary.linked
  · rw [caller_return_stack, last.stack]
    simp [stack, savedBase, BitVec.sub_add_cancel]
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by
      have all : ∀ j : Fin 13, frameSlot j.val ∈ frameSlots := by decide +kernel
      exact all i
    rw [caller_return_slot _ _ _ member, frameSlotAddress, savedOffset, frameSlot_index,
      last.mem, last.stack]
    simpa only [Nat.zero_add] using saved_word s boundary i

end Crypto.BlsFp2Sub.RISCV64
