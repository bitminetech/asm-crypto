import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Proofs.BlsFpSub.X86StandardCorrection
import Proofs.BlsFpSub.Limbs
import Proofs.BlsFpNeg.X86Serial

namespace Crypto.BlsFpSub.X86_64.Standard

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

open Crypto.BlsFpSub.X86_64 (inputs_effect difference_effect borrowMask)
open X86
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulusWords subLimbs)
open Crypto.BlsFpNeg.X86_64 (memoryWords outputWords nthWord writeWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.Poly1305 (addWord)

private def limbReg (i : Fin 6) : GPR :=
  [.rax, .rcx, .r8, .r9, .r10, .r11][i.val]

private theorem limb_value (s : Cpu) (i : Fin 6) :
    s.regs.get (limbReg i) = nthWord (outputWords s) i.val := by
  fin_cases i <;> rfl

private theorem read_word (s : Cpu) (base : Word) (i : Fin 6) :
    s.mem.readSize .q (base + BitVec.ofNat 64 (8 * i.val)) = nthWord (memoryWords s base) i.val := by
  fin_cases i <;> first | rfl | simp [memoryWords, nthWord]

private def carryInto (a b : Words) : Nat → Bool
  | 0 => false
  | i + 1 => (addWord (nthWord a i) (nthWord b i) (carryInto a b i)).2

private def laneSum (a b : Words) (i : Nat) :=
  addWord (nthWord a i) (nthWord b i) (carryInto a b i)

private theorem limb_sum (a b : Words) (i : Fin 6) :
    (laneSum a b i.val).1 = nthWord (addLimbs a b).1 i.val := by
  fin_cases i <;> rfl

private theorem limb_mask (a : Words) (mask : Word) (i : Fin 6) :
    nthWord a i.val &&& mask = nthWord (a.mask mask) i.val := by
  fin_cases i <;> rfl

private theorem tail_reg (i : Fin 6) (nonzero : 0 < i.val) : limbReg i ∈ tailRegisters := by
  fin_cases i <;> simp [limbReg, tailRegisters, GPR.noConfusion] at nonzero ⊢

private theorem saved_reg (i j : Fin 6) (later : i.val < j.val) :
    limbReg j ∉ ([.rax, .rdx, limbReg i] : List GPR) := by
  fin_cases i <;> fin_cases j <;> simp [limbReg, GPR.noConfusion] at later ⊢

private abbrev writePrefix := Crypto.HMACSHA256.ARM64.writeWords

private def startOffset (i : Nat) : Nat := 65 + 23 * (i - 1)

private structure Partial (s out : Cpu) (d : Words) (borrow : Bool) (i : Nat) : Prop where
  memory : byteView out.mem = writePrefix (byteView s.mem) (s.regs.get .rdi)
    (nthWord (addLimbs d (modulusWords.mask (borrowMask borrow))).1) i
  carry : out.flags.cf = carryInto d (modulusWords.mask (borrowMask borrow)) i
  mask : out.regs.get .rsi = borrowMask borrow
  output : out.regs.get .rdi = s.regs.get .rdi
  remaining : ∀ j : Fin 6, i ≤ j.val → out.regs.get (limbReg j) = nthWord d j.val
  pc : out.rip = s.rip + BitVec.ofNat 64 (startOffset i)
  live : out.ms = none

def PoolOutside (s : Cpu) : Prop :=
  ∀ (i : Fin 6) (j : Fin 8), 48 ≤ ((modulusAddress s.rip + BitVec.ofNat 64 (8 * i.val) +
    BitVec.ofNat 64 j.val) - s.regs.get .rdi).toNat

private theorem load_pool (s out : Cpu) (d : Words) (borrow : Bool) (i : Fin 6)
    (part : Partial s out d borrow i.val) (apart : PoolOutside s)
    (pool : memoryWords s (modulusAddress s.rip) = modulusWords) :
    out.mem.readSize .q (modulusAddress s.rip + BitVec.ofNat 64 (8 * i.val)) = nthWord modulusWords i.val := by
  rw [← pool, ← read_word s _ i, byteView_read64, byteView_read64, part.memory]
  exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (by
    have large := apart i j
    have inside := i.isLt
    omega))

attribute [local irreducible] execute addWord subLimbs

private theorem entry (s : Cpu) (live : s.ms = none)
    (pool : memoryWords s (modulusAddress s.rip) = modulusWords) :
    let diff := subLimbs (memoryWords s (s.regs.get .rsi)) (memoryWords s (s.regs.get .rdx))
    Partial s (execute firstLimb (execute differences (execute inputs s))) diff.1 diff.2 1 := by
  let loaded := execute inputs s
  let reduced := execute differences loaded
  obtain ⟨left, sameMemory, loadedLive, loadedPC, rightAddr, loadedRegs⟩ := inputs_effect s live
  obtain ⟨written, masked, reducedMemory, reducedLive, reducedPC, reducedRegs⟩ := difference_effect loaded loadedLive
  rw [left, rightAddr, show memoryWords loaded (s.regs.get .rdx) = memoryWords s (s.regs.get .rdx) by
    unfold memoryWords
    rw [show loaded.mem = s.mem from sameMemory]] at written masked
  have pc : reduced.rip = s.rip + 49#64 := by rw [reducedPC, loadedPC, BitVec.add_assoc]; rfl
  obtain ⟨firstWrite, carry, running, nextPC, firstRegs⟩ := first_effect reduced reducedLive s.rip pc
  let diff := subLimbs (memoryWords s (s.regs.get .rsi)) (memoryWords s (s.regs.get .rdx))
  have address : reduced.regs.get .rdi = s.regs.get .rdi :=
    (reducedRegs .rdi (by simp [GPR.noConfusion])).trans (loadedRegs .rdi (by simp [GPR.noConfusion]))
  have pool0 : reduced.mem.readSize .q (modulusAddress s.rip) = modulusWords.w0 := by
    rw [reducedMemory, sameMemory]
    simpa [memoryWords] using congrArg Words.w0 pool
  have word0 : reduced.regs.get .rax = diff.1.w0 := congrArg Words.w0 written
  rw [pool0, word0, masked] at firstWrite carry
  change Partial s (execute firstLimb reduced) diff.1 diff.2 1
  refine ⟨?_, carry, (firstRegs .rsi (by simp [GPR.noConfusion])).trans masked,
    (firstRegs .rdi (by simp [GPR.noConfusion])).trans address, ?_, ?_, running⟩
  · rw [firstWrite, byteView_write64, reducedMemory, sameMemory, address]
    simp only [writePrefix, Crypto.HMACSHA256.ARM64.writeWords, Nat.mul_zero, BitVec.add_zero]
    rfl
  · intro i nonzero
    have safe : limbReg i ∉ ([.rax, .rdx] : List GPR) := by
      intro access
      apply saved_reg 0 i (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at access ⊢
      exact access.imp id Or.inl
    rw [firstRegs _ safe, limb_value, written]
  · rw [nextPC, pc, BitVec.add_assoc]
    rfl

private theorem restore_limb (s out : Cpu) (d : Words) (borrow : Bool) (i : Fin 6)
    (nonzero : 0 < i.val) (part : Partial s out d borrow i.val)
    (apart : PoolOutside s) (pool : memoryWords s (modulusAddress s.rip) = modulusWords) :
    Partial s (execute (carryLimb (limbReg i) (8 * i.val) (startOffset i.val + 10)) out)
      d borrow (i.val + 1) := by
  obtain ⟨memory, carry, live, pc, regs⟩ := carry_effect out part.live (limbReg i) (tail_reg i nonzero)
    (8 * i.val) (startOffset i.val + 10)
  have address : out.rip + 10#64 + BitVec.ofNat 64 (x86ModulusOffset + 8 * i.val - (startOffset i.val + 10)) =
      modulusAddress s.rip + BitVec.ofNat 64 (8 * i.val) := by
    simp only [part.pc, modulusAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    have small := i.isLt
    unfold startOffset x86ModulusOffset
    omega
  rw [address, load_pool s out d borrow i part apart pool, part.mask, limb_mask,
    part.remaining i (Nat.le_refl _), part.carry] at memory carry
  refine ⟨?_, carry, ?_, ?_, ?_, ?_, live⟩
  · rw [memory, byteView_write64, part.memory, part.output]
    simp only [writePrefix, Crypto.HMACSHA256.ARM64.writeWords, ← limb_sum, laneSum]
  · rw [regs .rsi (by fin_cases i <;> simp [limbReg, GPR.noConfusion]), part.mask]
  · rw [regs .rdi (by fin_cases i <;> simp [limbReg, GPR.noConfusion]), part.output]
  · intro j later
    rw [regs _ (saved_reg i j (by omega)), part.remaining j (by omega)]
  · rw [pc, part.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    unfold startOffset
    omega

attribute [local semireducible] execute in
private theorem execute_append (front back : List Instr) (s : Cpu) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp only [execute, List.foldl_append]

private theorem body_parts (s : Cpu) : execute body s =
    execute (carryLimb .r11 40 167) (execute (carryLimb .r10 32 144) (execute (carryLimb .r9 24 121)
      (execute (carryLimb .r8 16 98) (execute (carryLimb .rcx 8 75)
        (execute firstLimb (execute differences (execute inputs s))))))) := by
  simp only [body, execute_append]

attribute [local irreducible] subtractResidues addLimbs

private def tailResult (first : Cpu) : Cpu :=
  let second := execute (carryLimb .rcx 8 75) first
  let third := execute (carryLimb .r8 16 98) second
  let fourth := execute (carryLimb .r9 24 121) third
  let fifth := execute (carryLimb .r10 32 144) fourth
  execute (carryLimb .r11 40 167) fifth

private theorem tail_serial (s first : Cpu) (d : Words) (borrow : Bool)
    (initial : Partial s first d borrow 1)
    (apart : PoolOutside s) (pool : memoryWords s (modulusAddress s.rip) = modulusWords) :
    Partial s (tailResult first) d borrow 6 := by
  let second := execute (carryLimb .rcx 8 75) first
  let third := execute (carryLimb .r8 16 98) second
  let fourth := execute (carryLimb .r9 24 121) third
  let fifth := execute (carryLimb .r10 32 144) fourth
  have after2 : Partial s second d borrow 2 := restore_limb s first d borrow (1 : Fin 6) (by decide) initial apart pool
  have after3 : Partial s third d borrow 3 := restore_limb s second d borrow (2 : Fin 6) (by decide) after2 apart pool
  have after4 : Partial s fourth d borrow 4 := restore_limb s third d borrow (3 : Fin 6) (by decide) after3 apart pool
  have after5 : Partial s fifth d borrow 5 := restore_limb s fourth d borrow (4 : Fin 6) (by decide) after4 apart pool
  exact restore_limb s fifth d borrow (5 : Fin 6) (by decide) after5 apart pool

private theorem corrected_words (a b : Words) :
    let diff := subLimbs a b
    (addLimbs diff.1 (modulusWords.mask (borrowMask diff.2))).1 = subtractResidues a b := by
  have mask (borrow : Bool) : borrowMask borrow = (if borrow then 18446744073709551615#64 else 0#64) := by
    cases borrow <;> rfl
  dsimp only
  rw [mask, correction_value]
  unfold subtractResidues
  rfl

set_option maxRecDepth 8192 in
theorem body_serial (s : Cpu) (live : s.ms = none)
    (pool : memoryWords s (modulusAddress s.rip) = modulusWords) (apart : PoolOutside s) :
    let out := execute body s
    let answer := subtractResidues (memoryWords s (s.regs.get .rsi)) (memoryWords s (s.regs.get .rdx))
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rdi) answer ∧ out.ms = none := by
  let a := memoryWords s (s.regs.get .rsi)
  let b := memoryWords s (s.regs.get .rdx)
  let diff := subLimbs a b
  let first := execute firstLimb (execute differences (execute inputs s))
  have native : execute body s = tailResult first := body_parts s
  have initial : Partial s first diff.1 diff.2 1 := entry s live pool
  have last : Partial s (tailResult first) diff.1 diff.2 6 := tail_serial s first diff.1 diff.2 initial apart pool
  have memory := last.memory
  have corrected : (addLimbs diff.1 (modulusWords.mask (borrowMask diff.2))).1 = subtractResidues a b :=
    corrected_words a b
  rw [corrected] at memory
  change byteView (execute body s).mem = writeWords (byteView s.mem) (s.regs.get .rdi) (subtractResidues a b) ∧
    (execute body s).ms = none
  rw [native]
  exact ⟨memory, last.live⟩

end Crypto.BlsFpSub.X86_64.Standard
