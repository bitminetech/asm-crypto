import Proofs.BlsFp2Sub.X86Entry
import Proofs.BlsFp2Add.MemoryFrame
import Proofs.BlsFp2Add.ARMEqual
import Proofs.BlsFp2Sub.Limbs
import Proofs.BlsFpSub.X86Equal

namespace Crypto.BlsFp2Sub.X86_64

open Crypto.BlsFp2Add.X86_64 (args callOffset enter keepPointers)
open X86
open Crypto.Baseline (Region)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64 savedReg)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords writeWords)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read original_words high_outside)
open Crypto.BlsFpSub (subtractResidues)
open Crypto.BlsFp2Add (Coefficients read_words_after_disjoint_writes)
open Crypto.BlsFpSub.X86_64 (clobbers body_context keeps_unclobbered PoolOutside body_serial modulusAddress)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase savedOffset store64_outside enteredFrame frame_saved_memory
  frame_saved_outside frame_saved_word restored_stack_and_link restored_register restored_live)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state callerStack caller_leave_execution)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta bv_add_sub_add_left read8_of_cell)

abbrev fpBody := Crypto.BlsFpSub.X86_64.body
abbrev fpCode := Crypto.BlsFpSub.X86_64.program

def destination (s : Cpu) : Region := ⟨s.regs.get .rdi, 96⟩
def left (s : Cpu) : Region := ⟨s.regs.get .rsi, 96⟩
def right (s : Cpu) : Region := ⟨s.regs.get .rdx, 96⟩
def modulusTable (s : Cpu) : Region := ⟨calleeAddr s.rip + BitVec.ofNat 64 Crypto.BlsFpSub.x86ModulusOffset, 48⟩
def scratch (s : Cpu) : Region := ⟨s.regs.get .rsp - 64#64, 64⟩
def outerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def readCoefficients (s : Cpu) (p : Val) : Coefficients :=
  ⟨memoryWords s p, memoryWords s (p + 48#64)⟩

structure Boundary (s : Cpu) : Prop where
  live : s.ms = none
  target : canonical (calleeAddr s.rip) = true
  lowerReturn : canonical (resume s.rip false) = true
  upperReturn : canonical (resume s.rip true) = true
  returnCanonical : canonical (s.mem.readSize .q (outerLink s).base) = true
  dstValid : (destination s).Valid
  leftValid : (left s).Valid
  rightValid : (right s).Valid
  poolValid : (modulusTable s).Valid
  scratchValid : (scratch s).Valid
  returnValid : (outerLink s).Valid
  scratchLeft : (scratch s).Disjoint (left s)
  scratchRight : (scratch s).Disjoint (right s)
  scratchResult : (scratch s).Disjoint (destination s)
  scratchPool : (scratch s).Disjoint (modulusTable s)
  scratchReturn : (scratch s).Disjoint (outerLink s)
  resultPool : (destination s).Disjoint (modulusTable s)
  resultReturn : (destination s).Disjoint (outerLink s)
  leftAlias : (destination s).base = (left s).base ∨ (destination s).Disjoint (left s)
  rightAlias : (destination s).base = (right s).base ∨ (destination s).Disjoint (right s)
  leftBound : (readCoefficients s (left s).base).canonical
  rightBound : (readCoefficients s (right s).base).canonical
  pool : memoryWords s (modulusTable s).base = modulusWords

def subtracted (s : Cpu) : Coefficients :=
  subtractCoefficients (readCoefficients s (left s).base) (readCoefficients s (right s).base)

def lowerSetup (s : Cpu) : Cpu := execute enter s
def lowCall (s : Cpu) : Cpu := called s.rip false (lowerSetup s)
def lowReturn (s : Cpu) : Cpu := execute fpCode (lowCall s)
def upperSetup (s : Cpu) : Cpu := execute (args true) (lowReturn s)
def highCall (s : Cpu) : Cpu := called s.rip true (upperSetup s)
def highReturn (s : Cpu) : Cpu := execute fpCode (highCall s)
def fullRun (s : Cpu) : Cpu := execute (Crypto.HMACSHA256.X86_64.returnCode 8#64 4) (highReturn s)

theorem mem_layout (s : Cpu) (p : Val) :
    memoryWords s p = readWords (byteView s.mem) p := by
  unfold memoryWords readWords
  simp only [byteView_read64]

private theorem folded_append (a b : List Instr) (s : Cpu) :
    execute (a ++ b) s = execute b (execute a s) := by simp only [execute, List.foldl_append]

private theorem body_saved (ops : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ ops, i ∈ fpBody) (r : GPR) (kept : r ∉ clobbers) :
    (execute ops s).regs.get r = s.regs.get r := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans
      (unchanged r (keeps_unclobbered i (within _ (by simp)) r kept))

private theorem ret_keeps (s : Cpu) (r : GPR) (away : r ≠ .rsp) :
    (step returnInstr s).regs.get r = s.regs.get r := by
  change (step ⟨.ret, 1⟩ s).regs.get r = _
  cases stopped : s.stopped <;>
    cases target : canonical (s.readMem .q (s.regs.get .rsp)) <;> cases machineError : s.ms <;>
    simp [step, stopped, Op.lockIllegal, target, machineError, Cpu.halt, Cpu.setReg, Value.writeView,
      Regs.get_set_ne, away.symm]

theorem callee_keeps (s : Cpu) (live : s.ms = none) (r : GPR)
    (kept : r ∉ clobbers) (away : r ≠ .rsp) : (execute fpCode s).regs.get r = s.regs.get r := by
  rw [Crypto.BlsFpSub.X86_64.program_end]
  exact (ret_keeps _ _ away).trans (body_saved fpBody s live (fun _ h => h) r kept)

set_option maxRecDepth 10000 in
private theorem leaf_serial (s : Cpu) (live : s.ms = none)
    (pool : memoryWords s (modulusAddress s.rip) = modulusWords) (apart : PoolOutside s)
    (linkOutside : ∀ j : Fin 8, 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - s.regs.get .rdi).toNat)
    (returnOK : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute fpCode s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rdi)
      (subtractResidues (memoryWords s (s.regs.get .rsi)) (memoryWords s (s.regs.get .rdx))) ∧
      out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 := by
  let before := execute fpBody s
  obtain ⟨written, running⟩ := body_serial s live pool apart
  have sp : before.regs.get .rsp = s.regs.get .rsp :=
    body_saved fpBody s live (fun _ h => h) _ (by decide)
  have link : before.mem.readSize .q (before.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [sp, byteView_read64, byteView_read64, written, writeWords]
    exact Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (fun j =>
      Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (linkOutside j))
  have ready : before.stopped = false := by simp [Cpu.stopped, show before.ms = none from running]
  rw [Crypto.BlsFpSub.X86_64.program_end s,
    Crypto.ChaCha20.X86_64.return_effect before ready (by rw [link]; exact returnOK)]
  exact ⟨written, running, link, by rw [Regs.get_set_same, sp]⟩

structure Entered (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + BitVec.ofNat 64 (callOffset false)
  mem : out.mem = pushedMemory s 6
  stack : out.regs.get .rsp = s.regs.get .rsp - 56#64
  dst : out.regs.get .rdi = (destination s).base
  left : out.regs.get .rsi = (left s).base
  right : out.regs.get .rdx = (right s).base
  dstSaved : out.regs.get .rbx = (destination s).base
  leftSaved : out.regs.get .rbp = (Crypto.BlsFp2Sub.X86_64.left s).base
  rightSaved : out.regs.get .r12 = (Crypto.BlsFp2Sub.X86_64.right s).base

set_option maxRecDepth 8192 in
theorem lower_setup (s : Cpu) (live : s.ms = none) : Entered s (lowerSetup s) := by
  unfold lowerSetup
  rw [prepare_lower s live]
  obtain ⟨ready, pc, regs, mem⟩ := entered_caller_state s 8#64 4
  constructor <;>
    simp (config := {decide := true}) [withArguments, remembered, argOffset, live, ready, pc, regs, mem,
      callerStack, callOffset, argLength, destination, left, right, Regs.get_set_ne, BitVec.add_assoc,
      BitVec.sub_eq_add_neg]
  all_goals rfl

theorem low_call_site (s : Cpu) (requirements : Boundary s) :
    step (callInstruction false) (lowerSetup s) = lowCall s :=
  call_effect s.rip false _ (lower_setup s requirements.live).live (lower_setup s requirements.live).pc requirements.target

private theorem call_outside (s : Cpu) (requirements : Boundary s) (p : Val)
    (outside : 64 ≤ (p - (scratch s).base).toNat) :
    (lowCall s).mem.read p = s.mem.read p := by
  have entered := lower_setup s requirements.live
  have bottom : (lowerSetup s).regs.get .rsp - 8#64 = (scratch s).base := by
    rw [entered.stack]
    unfold scratch
    rw [BitVec.sub_sub]
    rfl
  have pushedDistance : 48 ≤ (p - savedBase s).toNat := by
    have shift : savedBase s = (scratch s).base + 16#64 := by
      simp [savedBase, scratch, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [shift, ← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    change 48 ≤ (2 ^ 64 - 16 + (p - (scratch s).base).toNat) % 2 ^ 64
    have bound := (p - (scratch s).base).isLt
    omega
  unfold lowCall called
  rw [bottom, store64_outside _ _ _ _ (Nat.le_trans (by decide : 8 ≤ 64) outside),
    entered.mem, ← frame_saved_memory .entry]
  exact frame_saved_outside .entry s p pushedDistance

private theorem lower_read {s : Cpu} (requirements : Boundary s) (region : Region)
    (valid : region.Valid) (separate : (scratch s).Disjoint region) (off : Nat)
    (fits : off + 48 ≤ region.bytes) :
    memoryWords (lowCall s) (region.base + BitVec.ofNat 64 off) =
      memoryWords s (region.base + BitVec.ofNat 64 off) := by
  simp only [mem_layout]
  apply words_from_read
  intro i
  have read : (byteView (lowCall s).mem).read64 (region.base + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * i.val)) =
      (byteView s.mem).read64 (region.base + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * i.val)) := by
    rw [← byteView_read64, ← byteView_read64]
    apply Mem.readN_congr
    intro j jFit
    change j < 8 at jFit
    let p := region.base + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j
    have held : region.Contains p := by
      rw [show p = region.base + BitVec.ofNat 64 (off + 8 * i.val + j) by
        simp only [p, BitVec.ofNat_add, BitVec.add_assoc]]
      apply caller_region_contains_offset _ valid
      have iFit := i.isLt
      omega
    exact call_outside s requirements p
      (caller_outside_delta _ requirements.scratchValid _ (fun h => separate _ ⟨h, held⟩))
  rw [read]
  fin_cases i <;> simp [readWords, nthWord, BitVec.add_zero]

def scratchEntry (s : Cpu) : Val := (scratch s).base

def resultAfterLow (s : Cpu) : Arm64.Memory :=
  let p := (destination s).base
  writeWords (byteView (lowCall s).mem) p (subtracted s).c0

theorem low_stack (s : Cpu) (b : Boundary s) :
    (lowCall s).regs.get .rsp = scratchEntry s := by
  simp only [lowCall, called, Regs.get_set_same, (lower_setup s b.live).stack, scratchEntry, scratch, BitVec.sub_sub]
  rfl

theorem low_live (s : Cpu) (b : Boundary s) : (lowCall s).ms = none :=
  (lower_setup s b.live).live

structure LowerEffect (s : Cpu) : Prop where
  memory : byteView (lowReturn s).mem = resultAfterLow s
  next : (lowReturn s).rip = resume s.rip false
  stack : (lowReturn s).regs.get .rsp = s.regs.get .rsp - 56#64
  live : (lowReturn s).ms = none
  output : (lowReturn s).regs.get .rbx = (destination s).base
  left : (lowReturn s).regs.get .rbp = (left s).base
  right : (lowReturn s).regs.get .r12 = (right s).base

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem lower_effect (s : Cpu) (b : Boundary s) : LowerEffect s := by
  let prepared := lowerSetup s
  let callee := lowCall s
  have setup := lower_setup s b.live
  have out : callee.regs.get .rdi = (destination s).base := (called_reg s.rip false prepared .rdi (by decide)).trans setup.dst
  have a : callee.regs.get .rsi = (left s).base := (called_reg s.rip false prepared .rsi (by decide)).trans setup.left
  have d : callee.regs.get .rdx = (right s).base := (called_reg s.rip false prepared .rdx (by decide)).trans setup.right
  have inputA : memoryWords callee (callee.regs.get .rsi) = (readCoefficients s (left s).base).c0 := by
    rw [a]
    have reading := lower_read b (left s) b.leftValid b.scratchLeft 0 (by change 48 ≤ 96; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using reading
  have inputB : memoryWords callee (callee.regs.get .rdx) = (readCoefficients s (right s).base).c0 := by
    rw [d]
    have reading := lower_read b (right s) b.rightValid b.scratchRight 0 (by change 48 ≤ 96; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using reading
  have poolRead : memoryWords callee (modulusAddress callee.rip) = modulusWords := by
    change memoryWords callee (modulusTable s).base = _
    have reading := lower_read b (modulusTable s) b.poolValid b.scratchPool 0 (by change 48 ≤ 48; decide)
    have same : memoryWords callee (modulusTable s).base = memoryWords s (modulusTable s).base := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using reading
    exact same.trans b.pool
  have retValue : callee.mem.readSize .q (callee.regs.get .rsp) = resume s.rip false :=
    called_read_return s.rip false prepared
  have poolOutside : PoolOutside callee := by
    intro i j
    rw [show modulusAddress callee.rip = (modulusTable s).base from rfl, out,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    have fits : 8 * i.val + j.val < 48 := by
      have := i.isLt
      have := j.isLt
      omega
    have apart := caller_outside_delta _ b.dstValid ((modulusTable s).base + BitVec.ofNat 64 (8 * i.val + j.val))
      (fun overlap => b.resultPool _ ⟨overlap, caller_region_contains_offset _ b.poolValid _ fits⟩)
    exact Nat.le_trans (by decide : 48 ≤ 96) apart
  have linkOutside (i : Fin 8) :
      48 ≤ (callee.regs.get .rsp + BitVec.ofNat 64 i.val - callee.regs.get .rdi).toNat := by
    rw [out, low_stack s b]
    have apart := caller_outside_delta _ b.dstValid ((scratch s).base + BitVec.ofNat 64 i.val)
      (fun overlap => b.scratchResult _ ⟨caller_region_contains_offset _ b.scratchValid i.val
        (by have hi := i.isLt; change i.val < 64; omega), overlap⟩)
    exact Nat.le_trans (by decide : 48 ≤ 96) apart
  obtain ⟨memory, live, pc, sp⟩ := leaf_serial callee (low_live s b) poolRead poolOutside linkOutside
    (retValue.symm ▸ b.lowerReturn)
  refine ⟨?_, pc.trans retValue, ?_, live, ?_, ?_, ?_⟩
  · change byteView (execute fpCode callee).mem = _
    rw [memory, inputA, inputB, out]
    rfl
  · change (execute fpCode callee).regs.get .rsp = _
    rw [sp, low_stack s b]
    simp [scratchEntry, scratch, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · exact (callee_keeps callee (low_live s b) .rbx (by decide) (by decide)).trans
      ((called_reg s.rip false prepared .rbx (by decide)).trans setup.dstSaved)
  · exact (callee_keeps callee (low_live s b) .rbp (by decide) (by decide)).trans
      ((called_reg s.rip false prepared .rbp (by decide)).trans setup.leftSaved)
  · exact (callee_keeps callee (low_live s b) .r12 (by decide) (by decide)).trans
      ((called_reg s.rip false prepared .r12 (by decide)).trans setup.rightSaved)

attribute [local irreducible] lowReturn

structure PreparedHigh (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + BitVec.ofNat 64 (callOffset true)
  mem : out.mem = (lowReturn s).mem
  stack : out.regs.get .rsp = s.regs.get .rsp - 56#64
  dst : out.regs.get .rdi = (destination s).base + 48#64
  left : out.regs.get .rsi = (left s).base + 48#64
  right : out.regs.get .rdx = (right s).base + 48#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem upper_setup (s : Cpu) (b : Boundary s) : PreparedHigh s (upperSetup s) := by
  have lower := lower_effect s b
  unfold upperSetup
  rw [args_effect true _ lower.live]
  have geom : BitVec.ofNat 64 (callOffset false + 5) + argLength true = BitVec.ofNat 64 (callOffset true) := by decide
  refine ⟨lower.live, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [withArguments, lower.next, resume, BitVec.add_assoc, geom]
  · simp (config := {decide := true}) [withArguments, Regs.get_set_ne, lower.stack]
  · simp (config := {decide := true}) [withArguments, argOffset, Regs.get_set_ne, lower.output]
  · simp (config := {decide := true}) [withArguments, argOffset, Regs.get_set_ne, lower.left]
  · simp (config := {decide := true}) [withArguments, argOffset, lower.right]

theorem high_call_site (s : Cpu) (b : Boundary s) :
    step (callInstruction true) (upperSetup s) = highCall s :=
  call_effect s.rip true _ (upper_setup s b).live (upper_setup s b).pc b.target

private theorem high_outside_delta {p d : Val} (away : 96 ≤ (p - d).toNat) :
    48 ≤ (p - (d + 48#64)).toNat := by
  rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  change 48 ≤ (2 ^ 64 - 48 + (p - d).toNat) % 2 ^ 64
  have bound := (p - d).isLt
  omega

theorem high_stack (s : Cpu) (b : Boundary s) :
    (highCall s).regs.get .rsp = scratchEntry s := by
  simp only [highCall, called, Regs.get_set_same, (upper_setup s b).stack, scratchEntry, scratch, BitVec.sub_sub]
  rfl

theorem high_live (s : Cpu) (b : Boundary s) : (highCall s).ms = none := by
  simp only [highCall, called]
  exact (upper_setup s b).live

theorem high_mem (s : Cpu) (b : Boundary s) :
    (highCall s).mem = (lowReturn s).mem.writeSize .q (scratchEntry s) (resume s.rip true) := by
  have addr : (upperSetup s).regs.get .rsp - 8#64 = scratchEntry s := by
    have current := high_stack s b
    simpa only [highCall, called, Regs.get_set_same] using current
  change (upperSetup s).mem.writeSize .q ((upperSetup s).regs.get .rsp - 8#64) (resume s.rip true) = _
  rw [addr]
  rw [(upper_setup s b).mem]

private theorem high_read {s : Cpu} (boundary : Boundary s) (region : Region) (valid : region.Valid)
    (separate : (scratch s).Disjoint region) (off : Nat) (fits : off + 48 ≤ region.bytes)
    (untouched : ∀ j : Fin 48,
      48 ≤ (region.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j.val - (destination s).base).toNat) :
    memoryWords (highCall s) (region.base + BitVec.ofNat 64 off) =
      memoryWords s (region.base + BitVec.ofNat 64 off) := by
  let p := region.base + BitVec.ofNat 64 off
  have lastPush : readWords (byteView (highCall s).mem) p = readWords (byteView (lowReturn s).mem) p := by
    apply words_from_read
    intro i
    have sameWord : (byteView (highCall s).mem).read64 (p + BitVec.ofNat 64 (8 * i.val)) =
        (byteView (lowReturn s).mem).read64 (p + BitVec.ofNat 64 (8 * i.val)) := by
      rw [← byteView_read64, ← byteView_read64]
      apply Mem.readN_congr
      intro j jFit
      change j < 8 at jFit
      let addr := p + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j
      have held : region.Contains addr := by
        rw [show addr = region.base + BitVec.ofNat 64 (off + 8 * i.val + j) by
          simp only [addr, p, BitVec.ofNat_add, BitVec.add_assoc]]
        apply caller_region_contains_offset _ valid
        have iFit := i.isLt
        omega
      have outside := caller_outside_delta _ boundary.scratchValid addr
        (fun overlap => separate _ ⟨overlap, held⟩)
      rw [high_mem s boundary]
      exact store64_outside _ _ _ _ (Nat.le_trans (by decide : 8 ≤ 64) outside)
    rw [sameWord]
    fin_cases i <;> simp [readWords, nthWord, BitVec.add_zero]
  rw [mem_layout, lastPush, (lower_effect s boundary).memory]
  have same := original_words (byteView (lowCall s).mem) (destination s).base p
    (subtracted s).c0 untouched
  exact same.trans (by
    simpa only [mem_layout] using lower_read boundary region valid separate off fits)

def resultAfterHigh (s : Cpu) : Arm64.Memory :=
  let p := (destination s).base + 48#64
  writeWords (byteView (highCall s).mem) p (subtracted s).c1

structure UpperEffect (s : Cpu) : Prop where
  memory : byteView (highReturn s).mem = resultAfterHigh s
  next : (highReturn s).rip = resume s.rip true
  stack : (highReturn s).regs.get .rsp = s.regs.get .rsp - 56#64
  live : (highReturn s).ms = none

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem upper_effect (s : Cpu) (b : Boundary s) : UpperEffect s := by
  let prepared := upperSetup s
  let callee := highCall s
  have setup := upper_setup s b
  have out : callee.regs.get .rdi = (destination s).base + 48#64 := (called_reg s.rip true prepared .rdi (by decide)).trans setup.dst
  have a : callee.regs.get .rsi = (left s).base + 48#64 := (called_reg s.rip true prepared .rsi (by decide)).trans setup.left
  have d : callee.regs.get .rdx = (right s).base + 48#64 := (called_reg s.rip true prepared .rdx (by decide)).trans setup.right
  have inputA : memoryWords callee (callee.regs.get .rsi) = (readCoefficients s (left s).base).c1 := by
    rw [a]
    exact high_read b (left s) b.leftValid b.scratchLeft 48 (by change 96 ≤ 96; decide)
      (high_outside _ _ b.dstValid b.leftValid b.leftAlias)
  have inputB : memoryWords callee (callee.regs.get .rdx) = (readCoefficients s (right s).base).c1 := by
    rw [d]
    exact high_read b (right s) b.rightValid b.scratchRight 48 (by change 96 ≤ 96; decide)
      (high_outside _ _ b.dstValid b.rightValid b.rightAlias)
  have poolApart (i : Fin 48) :
      96 ≤ ((modulusTable s).base + BitVec.ofNat 64 i.val - (destination s).base).toNat :=
    caller_outside_delta _ b.dstValid _ (fun overlap => b.resultPool _
      ⟨overlap, caller_region_contains_offset _ b.poolValid i.val i.isLt⟩)
  have poolRead : memoryWords callee (modulusAddress callee.rip) = modulusWords := by
    change memoryWords callee (modulusTable s).base = _
    have reading := high_read b (modulusTable s) b.poolValid b.scratchPool 0 (by change 48 ≤ 48; decide)
      (fun j => by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        using Nat.le_trans (by decide : 48 ≤ 96) (poolApart j))
    have same : memoryWords callee (modulusTable s).base = memoryWords s (modulusTable s).base := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using reading
    exact same.trans b.pool
  have retValue : callee.mem.readSize .q (callee.regs.get .rsp) = resume s.rip true :=
    called_read_return s.rip true prepared
  have poolOutside : PoolOutside callee := by
    intro i j
    rw [show modulusAddress callee.rip = (modulusTable s).base from rfl, out,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    have fits : 8 * i.val + j.val < 48 := by
      have := i.isLt
      have := j.isLt
      omega
    have apart := caller_outside_delta _ b.dstValid ((modulusTable s).base + BitVec.ofNat 64 (8 * i.val + j.val))
      (fun overlap => b.resultPool _ ⟨overlap, caller_region_contains_offset _ b.poolValid _ fits⟩)
    exact high_outside_delta apart
  have linkOutside (i : Fin 8) :
      48 ≤ (callee.regs.get .rsp + BitVec.ofNat 64 i.val - callee.regs.get .rdi).toNat := by
    rw [out, high_stack s b]
    have apart := caller_outside_delta _ b.dstValid ((scratch s).base + BitVec.ofNat 64 i.val)
      (fun overlap => b.scratchResult _ ⟨caller_region_contains_offset _ b.scratchValid i.val
        (by have hi := i.isLt; change i.val < 64; omega), overlap⟩)
    exact high_outside_delta apart
  obtain ⟨memory, live, pc, sp⟩ := leaf_serial callee (high_live s b) poolRead poolOutside linkOutside
    (retValue.symm ▸ b.upperReturn)
  refine ⟨?_, pc.trans retValue, ?_, live⟩
  · change byteView (execute fpCode callee).mem = _
    rw [memory, inputA, inputB, out]
    rfl
  · change (execute fpCode callee).regs.get .rsp = _
    rw [sp, high_stack s b]
    simp [scratchEntry, scratch, BitVec.sub_eq_add_neg, BitVec.add_assoc]


attribute [local irreducible] highReturn

set_option maxRecDepth 8192 in
private theorem lower_byte (s : Cpu) (b : Boundary s) (p : Val)
    (outside : 48 ≤ (p - (destination s).base).toNat) :
    (lowReturn s).mem.read p = (lowCall s).mem.read p := by
  have memory := (lower_effect s b).memory
  have same : (byteView (lowReturn s).mem).cells p = (byteView (lowCall s).mem).cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) memory).trans (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ outside)
  simpa only [byteView_read] using read8_of_cell p same

set_option maxRecDepth 8192 in
private theorem upper_byte (s : Cpu) (b : Boundary s) (p : Val)
    (outside : 96 ≤ (p - (destination s).base).toNat) :
    (highReturn s).mem.read p = (highCall s).mem.read p := by
  have memory := (upper_effect s b).memory
  have same : (byteView (highReturn s).mem).cells p = (byteView (highCall s).mem).cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) memory).trans
      (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (high_outside_delta outside))
  simpa only [byteView_read] using read8_of_cell p same

theorem saved_byte (s : Cpu) (b : Boundary s) (p : Val)
    (out : 96 ≤ (p - (destination s).base).toNat)
    (outsideCall : 8 ≤ (p - scratchEntry s).toNat) :
    (highReturn s).mem.read p = (pushedMemory s 6).read p := by
  have firstCall :
      (lowCall s).mem.read p = (pushedMemory s 6).read p := by
    have address : (lowerSetup s).regs.get .rsp - 8#64 = scratchEntry s := by
      simpa only [lowCall, called, Regs.get_set_same] using low_stack s b
    unfold lowCall called
    rw [address, store64_outside _ _ _ _ outsideCall, (lower_setup s b.live).mem]
  calc
    _ = (highCall s).mem.read p := upper_byte s b p out
    _ = (lowReturn s).mem.read p := by
      rw [high_mem s b]
      exact store64_outside _ _ _ _ outsideCall
    _ = (lowCall s).mem.read p := lower_byte s b p (Nat.le_trans (by decide : 48 ≤ 96) out)
    _ = _ := firstCall

private theorem link_original (s : Cpu) (b : Boundary s) :
    (highReturn s).mem.readSize .q (outerLink s).base = s.mem.readSize .q (outerLink s).base := by
  apply Mem.readN_congr
  intro i hi
  change i < 8 at hi
  let p := (outerLink s).base + BitVec.ofNat 64 i
  have held := caller_region_contains_offset _ b.returnValid i hi
  have outside := caller_outside_delta _ b.scratchValid p (fun over => b.scratchReturn _ ⟨over, held⟩)
  have dst := caller_outside_delta _ b.dstValid p (fun over => b.resultReturn _ ⟨over, held⟩)
  have pushedDistance : 48 ≤ (p - savedBase s).toNat := by
    have shift : savedBase s = scratchEntry s + 16#64 := by
      simp [savedBase, scratchEntry, scratch, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [shift, ← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    change 48 ≤ (2 ^ 64 - 16 + (p - scratchEntry s).toNat) % 2 ^ 64
    change 64 ≤ (p - scratchEntry s).toNat at outside
    have limit := (p - scratchEntry s).isLt
    omega
  exact (saved_byte s b p dst (Nat.le_trans (by decide : 8 ≤ 64) outside)).trans
    (by rw [← frame_saved_memory .entry]; exact frame_saved_outside .entry s p pushedDistance)

private theorem callee_saved (s : Cpu) (b : Boundary s) (slot : Fin 6) :
    (highReturn s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset slot)) = s.regs.get (savedReg slot) := by
  have read : (highReturn s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset slot)) =
      (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset slot)) := by
    apply Mem.readN_congr
    intro i hi
    change i < 8 at hi
    let p := savedBase s + BitVec.ofNat 64 (savedOffset slot) + BitVec.ofNat 64 i
    have address : p = (scratch s).base + BitVec.ofNat 64 (16 + savedOffset slot + i) := by
      simp only [p, savedBase, scratch, BitVec.sub_eq_add_neg, BitVec.ofNat_add, BitVec.add_assoc]
      rw [← BitVec.add_assoc (-64#64) 16#64, show -64#64 + 16#64 = -48#64 by decide]
    have fits : 16 + savedOffset slot + i < 64 := by
      have bound := slot.isLt
      unfold savedOffset
      omega
    have held : (scratch s).Contains p := by
      rw [address]
      exact caller_region_contains_offset _ b.scratchValid _ fits
    have dst := caller_outside_delta _ b.dstValid p (fun over => b.scratchResult _ ⟨held, over⟩)
    have linkApart : 8 ≤ (p - scratchEntry s).toNat := by
      rw [address, scratchEntry, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact saved_byte s b p dst linkApart
  rw [read, ← frame_saved_memory .entry]
  exact frame_saved_word .entry s slot

structure Outcome (s out : Cpu) : Prop where
  memory : byteView out.mem = resultAfterHigh s
  pc : out.rip = s.mem.readSize .q (outerLink s).base
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem serial (s : Cpu) (b : Boundary s) : Outcome s (fullRun s) := by
  let before := highReturn s
  have high := upper_effect s b
  have retAddr : before.regs.get .rsp + 8#64 + 48#64 = (outerLink s).base := by
    rw [high.stack]
    simp [outerLink, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have retWord := link_original s b
  have target : canonical (before.mem.readSize .q (before.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [retAddr, retWord]
    exact b.returnCanonical
  unfold fullRun
  rw [caller_leave_execution _ _ _ high.live target]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link before 8#64 4
  refine ⟨(congrArg byteView memory).trans high.memory, ?_, ?_, (restored_live _ _ _).trans high.live, ?_⟩
  · rw [pc, retAddr, retWord]
  · rw [sp, high.stack]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro slot
    rw [restored_register, high.stack]
    have restoreAddr : s.regs.get .rsp - 56#64 + 8#64 + BitVec.ofNat 64 (8 * (5 - slot.val)) =
        savedBase s + BitVec.ofNat 64 (savedOffset slot) := by
      simp only [savedBase, savedOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [← BitVec.add_assoc (-56#64) 8#64, show -56#64 + 8#64 = -48#64 by decide]
    rw [restoreAddr]
    exact callee_saved s b slot

end Crypto.BlsFp2Sub.X86_64
