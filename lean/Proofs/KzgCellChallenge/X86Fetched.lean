import Proofs.KzgCellChallenge.X86Code
import Proofs.KzgChallenge.X86CopyMemory
import Proofs.X86_64.LinkedExecution

set_option autoImplicit false

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.Challenge.X86_64 (repeat_platform repeat_memory_effect)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ScalarLeaf MemoryEffect ObservedByte ReadsAgree platformState scalar_platform_frame)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses localAccesses_overlay PermittedAccesses copyByte)
open Crypto.Keccak256 (byteLength)

def chunkWidths : List Nat :=
  [
    1, 1, 2, 2, 2, 2, 4, 3, 3, 3, 4, 4, 4, 7, 5, 5, 4, 4, 9, 7, 5, 7, 5, 10,
    5, 10, 5, 3, 3, 5, 3, 3, 5, 5, 3, 3, 2, 4, 4, 5, 2, 4, 2, 3, 3, 2, 4, 4,
    3, 3, 4, 4, 3, 4, 4, 3, 4, 4, 5, 2, 4, 4, 5, 2, 4, 2, 3, 3, 3, 5, 3, 3,
    5, 4, 2, 2, 2, 2, 1, 1, 1]

private def splitCode (m : Array UInt8) : Nat → List Nat → List (Array UInt8)
  | _, [] => []
  | off, width :: remaining => m.extract off (off + width) :: splitCode m (off + width) remaining

def chunks (image : Image) : List (Array UInt8) := splitCode image.linked.code.data 0 chunkWidths

set_option maxHeartbeats 1500000 in
theorem chunks_match (image : Image) :
    (chunks image).foldl (· ++ ·) #[] = image.linked.code.data := by
  cases image <;> decide +kernel

def decodeChunk (bytes : Array UInt8) : Option Instr := decodeBytes bytes 0

def reverseOp : Instr := ⟨.bswap .q .rax, 3⟩
def payloadShift : Instr := ⟨.shift .shl .q (.reg .rsi) (.imm8 11), 4⟩

inductive Form : Instr → Prop
  | scalar {op : Instr} (legal : ScalarLeaf op) : Form op
  | direct (disp : Val) : Form ⟨.call (.rel disp), 5⟩
  | copy : Form copyByte
  | reverse : Form reverseOp
  | payload : Form payloadShift
  | multiply (dst source : GPR) (factor : Val) (width : Nat) :
      Form ⟨.imulr .q dst (.reg source) (some factor), width⟩

def observes (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .imulr .q _ (.reg _) (some _) => some []
  | _ => localAccesses s i

theorem observes_overlay (s : Cpu) (m : Mem) (i : Instr) : observes {s with mem := m} i = observes s i := by
  cases i with
  | mk op len =>
    cases op <;> simp only [observes, localAccesses_overlay]

private theorem multiply_memory (s : Cpu) (other : Mem) (dst src : GPR) (factor : Val) (width : Nat)
    (live : s.ms = none) :
    (step ⟨.imulr .q dst (.reg src) (some factor), width⟩ s).mem = s.mem ∧
      step ⟨.imulr .q dst (.reg src) (some factor), width⟩ {s with mem := other} =
        {step ⟨.imulr .q dst (.reg src) (some factor), width⟩ s with mem := other} := by
  rw [step_imulr _ _ _ _ live (by decide) rfl, step_imulr _ _ _ _ (by exact live) (by decide) rfl]
  exact ⟨rfl, rfl⟩

private theorem reverse_effect (s : Cpu) (live : s.ms = none) :
    step reverseOp s = {s with
      regs := s.regs.set .rax (Value.bswap .q (s.regs.get .rax)), rip := s.rip + 3#64} := by
  simp [reverseOp, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg]

theorem word_linear (s : Cpu) (live : s.ms = none) :
    (step reverseOp s).rip = s.rip + 3#64 ∧ (step payloadShift s).rip = s.rip + 4#64 := by
  constructor
  · rw [reverse_effect _ live]
  · rw [payloadShift, step_shift_reg_nonzero _ _ _ _ live (by decide)]

private theorem Form.platform {i : Instr} (form : Form i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | scalar legal => exact scalar_platform_frame _ s legal
  | direct d =>
    simp [X86.step, Cpu.stopped, live, platformState, Cpu.halt, Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem]
    split <;> simp_all
  | copy => exact repeat_platform s live
  | reverse => rw [reverse_effect _ live]; rfl
  | payload =>
    rw [payloadShift, step_shift_reg_nonzero _ _ _ _ live (by decide)]
    have keep (a b : Val) (count : Nat) (c o f : Bool) (flags : Flags) :
        (Flags.shiftFlags .shl .q a b count c o f flags).df = flags.df := rfl
    simp [platformState, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, keep]
  | multiply dst src factor width =>
    rw [step_imulr _ _ _ _ live (by decide) rfl]
    rfl

private theorem Form.memory {i : Instr} (form : Form i) (s : Cpu) (other : Mem) (data : List DataAccess)
    (live : s.ms = none) (obs : observes s i = some data) (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | scalar legal =>
    obtain ⟨shape, h⟩ := legal
    have standard : observes s i = localAccesses s i := by
      rcases i with ⟨op, len⟩
      change op = shape.op at h
      subst op
      cases shape <;> rfl
    rw [standard, Crypto.HMACSHA256.X86_64.scalar_accesses ⟨shape, h⟩] at obs
    exact Crypto.X86_64.scalar_memory_effect _ s other data ⟨shape, h⟩ obs reads
  | direct d =>
    by_cases can : canonical (s.rip + 5#64 + d) = true
    · rw [Crypto.HMACSHA256.X86_64.direct_call _ _ live can,
        Crypto.HMACSHA256.X86_64.direct_call (s := {s with mem := other}) _ live can]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at obs
      obtain rfl := Option.some.inj obs
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [X86.step, Cpu.stopped, live, Cpu.halt, can, MemoryEffect.apply]
  | copy => exact repeat_memory_effect s other data live obs reads
  | reverse =>
    rw [reverse_effect _ live, reverse_effect {s with mem := other} live]
    exact ⟨.none, fun _ empty => empty.elim, rfl, rfl⟩
  | payload =>
    rw [payloadShift, step_shift_reg_nonzero _ _ _ _ live (by decide),
      step_shift_reg_nonzero (s := {s with mem := other}) _ _ _ _ live (by decide)]
    exact ⟨.none, fun _ empty => empty.elim, rfl, rfl⟩
  | multiply dst src factor width =>
    refine ⟨.none, fun _ empty => empty.elim, (multiply_memory s other dst src factor width live).1,
      (multiply_memory s other dst src factor width live).2⟩

def family (image : Image) (base : Val) : Family Unit where
  bytes := fun _ => chunks image
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := fun _ => Form
  observes := fun _ => observes
  observes_overlay := fun _ => observes_overlay
  memory_effect := Form.memory
  platform := Form.platform

theorem fetched_step {image : Image} {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    {authority : Authority} {accesses : List DataAccess}
    (site : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks image) off = some i)
    (pc : s.rip = base + BitVec.ofNat 64 off) (small : off < 2 ^ 64) (code : loaded (chunks image) base s)
    (live : s.ms = none) (known : Form i) (data : observes s i = some accesses)
    (allowed : PermittedAccesses authority s i accesses) :
    LinkedReplay (family image base) authority s [(s.rip, i, accesses)] (step i s) :=
  .step (r := ()) live (fetch_loaded code pc small site) known data allowed (.nil _)

end Crypto.Kzg.CellChallenge.X86_64
