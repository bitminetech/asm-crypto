import Proofs.BlsFpAdd.X86StandardArithmetic
import Proofs.BlsFpAdd.X86StandardPrefix
import Proofs.X86_64.WordExecution

namespace Crypto.BlsFpAdd.X86_64.Standard

open X86
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords subLimbs)
open Crypto.BlsFpSub (addLimbs)
open Crypto.BlsFpNeg.X86_64 (memoryWords outputWords writeWords nthWord stores_effect)
open Crypto.BlsFpSub.X86_64 (inputs inputs_effect)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.X86_64 (byteView byteView_read64 word_step WordInst WordOp DataState project)

private theorem clear_step (s : Cpu) (live : s.ms = none) :
    let out := X86.step zeroStatus s
    out.ms = none ∧ out.rip = s.rip + 2 ∧ out.mem = s.mem ∧ out.regs = s.regs.set .rax 0 := by
  obtain ⟨proj, hl, rip⟩ := word_step (.rr .xor .rax .rax) s 2 live
  refine ⟨hl, rip, congrArg DataState.mem proj, ?_⟩
  simpa [WordInst.eval, WordOp.apply, DataState.put, project, DataState.word, zeroStatus] using congrArg DataState.regs proj

private theorem read_stored (s out : Cpu) (p : Word) (words : Words)
    (written : byteView out.mem = writeWords (byteView s.mem) p words) :
    memoryWords out p = words := by
  have hit (i : Fin 6) : out.mem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) = nthWord words i.val := by
    rw [byteView_read64, written, writeWords, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have h0 := hit 0
  have h1 := hit 1
  have h2 := hit 2
  have h3 := hit 3
  have h4 := hit 4
  have h5 := hit 5
  cases words
  simp [memoryWords, nthWord] at h0 h1 h2 h3 h4 h5 ⊢
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem preserved_read64 (m : Arm64.Memory) (out p : Word) (words : Words)
    (apart : ∀ i : Fin 8, 48 ≤ (p + BitVec.ofNat 64 i.val - out).toNat) :
    (writeWords m out words).read64 p = m.read64 p :=
  read64_eq_of_cells _ (fun i => writeWords_outside m out (nthWord words) 6 _ (apart i))

private theorem preserved_words (s out : Cpu) (output p : Word) (words : Words)
    (written : byteView out.mem = writeWords (byteView s.mem) output words)
    (apart : ∀ i : Fin 48, 48 ≤ (p + BitVec.ofNat 64 i.val - output).toNat) :
    memoryWords out p = memoryWords s p := by
  have read (off : Nat) (fits : off + 8 ≤ 48) :
      out.mem.readSize .q (p + BitVec.ofNat 64 off) = s.mem.readSize .q (p + BitVec.ofNat 64 off) := by
    rw [byteView_read64, byteView_read64, written]
    apply preserved_read64
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact apart ⟨off + i.val, by have := i.isLt; omega⟩
  change Words.mk (out.mem.readSize .q p) (out.mem.readSize .q (p + 8#64))
    (out.mem.readSize .q (p + 16#64)) (out.mem.readSize .q (p + 24#64))
    (out.mem.readSize .q (p + 32#64)) (out.mem.readSize .q (p + 40#64)) =
    Words.mk (s.mem.readSize .q p) (s.mem.readSize .q (p + 8#64))
    (s.mem.readSize .q (p + 16#64)) (s.mem.readSize .q (p + 24#64))
    (s.mem.readSize .q (p + 32#64)) (s.mem.readSize .q (p + 40#64))
  have zero := read 0 (by decide)
  change out.mem.readSize .q (p + 0#64) = s.mem.readSize .q (p + 0#64) at zero
  rw [BitVec.add_zero] at zero
  rw [zero]
  rw [read 8 (by decide), read 16 (by decide), read 24 (by decide), read 32 (by decide), read 40 (by decide)]

def constantAddr (s : Cpu) : Word := s.rip + BitVec.ofNat 64 x86ModulusOffset

structure Boundary (s : Cpu) : Prop where
  left : (memoryWords s (s.regs.get .rsi)).value < modulus
  right : (memoryWords s (s.regs.get .rdx)).value < modulus
  constant : memoryWords s (constantAddr s) = modulusWords
  constantApart : ∀ i : Fin 48, 48 ≤ (constantAddr s + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat
  returnApart : ∀ i : Fin 8, 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

private theorem execute_append (front tail : List Instr) (s : Cpu) :
    execute (front ++ tail) s = execute tail (execute front s) := by simp only [execute, List.foldl_append]

attribute [local irreducible] execute

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem serial (s : Cpu) (live : s.ms = none) (boundary : Boundary s) :
    let a := memoryWords s (s.regs.get .rsi)
    let b := memoryWords s (s.regs.get .rdx)
    let out := execute code s
    byteView out.mem =
      writeWords (writeWords (byteView s.mem) (s.regs.get .rdi) (addLimbs a b).1)
        (s.regs.get .rdi) (addResidues a b) ∧ out.ms = none ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.regs.get .rax = 0#64 := by
  let a := memoryWords s (s.regs.get .rsi)
  let b := memoryWords s (s.regs.get .rdx)
  let sum := (addLimbs a b).1
  let loaded := execute inputs s
  let added := execute additions loaded
  let saved := execute stores added
  let reduced := execute reduce saved
  let selected := execute select reduced
  let written := execute stores selected
  obtain ⟨first, loadMem, loadLive, loadPC, source, loadRegs⟩ := inputs_effect s live
  obtain ⟨sumWords, carry, addedDst, addedStack, addedMem, addedLive, addedPC⟩ :=
    additions_effect loaded loadLive
  have right : memoryWords loaded (loaded.regs.get .rdx) = b := by
    unfold memoryWords
    rw [show loaded.mem = _ from loadMem, show loaded.regs.get .rdx = _ from source]
    rfl
  rw [first, right] at sumWords carry
  have carryZero : added.regs.get .rsi = 0#64 := by
    have noCarry := add_no_carry a b boundary.left boundary.right
    exact carry.trans (by rw [noCarry]; rfl)
  have dst : added.regs.get .rdi = s.regs.get .rdi := addedDst.trans (loadRegs .rdi (by simp))
  have stack : added.regs.get .rsp = s.regs.get .rsp := addedStack.trans (loadRegs .rsp (by simp))
  obtain ⟨savedMem, _⟩ := stores_effect added addedLive
  obtain ⟨savedRegs, _, savedLive, savedPC⟩ := stores_frame added addedLive
  have savedImage : byteView saved.mem = writeWords (byteView s.mem) (s.regs.get .rdi) sum := by
    have stored : byteView saved.mem = _ := savedMem
    rw [stored, dst, addedMem, loadMem, sumWords]
  have savedWords : outputWords saved = sum := by
    unfold outputWords
    rw [savedRegs]
    exact sumWords
  have poolAddr : saved.rip + BitVec.ofNat 64 (x86ModulusOffset - 72) = constantAddr s := by
    rw [savedPC, addedPC, loadPC]
    simp only [constantAddr, BitVec.add_assoc]
    rfl
  have poolWords : memoryWords saved (saved.rip + BitVec.ofNat 64 (x86ModulusOffset - 72)) = modulusWords := by
    rw [poolAddr, preserved_words s saved _ _ sum savedImage boundary.constantApart]
    exact boundary.constant
  have savedCarry : saved.regs.get .rsi = 0#64 :=
    (congrArg (fun regs : Regs => regs.get .rsi) savedRegs).trans carryZero
  obtain ⟨difference, borrow, reducedDst, reducedStack, reducedMem, reducedLive⟩ :=
    reduce_effect saved savedLive savedCarry
  rw [savedWords, poolWords] at difference borrow
  have reducedDst' : reduced.regs.get .rdi = s.regs.get .rdi :=
    reducedDst.trans ((congrArg (fun regs : Regs => regs.get .rdi) savedRegs).trans dst)
  have reducedStack' : reduced.regs.get .rsp = s.regs.get .rsp :=
    reducedStack.trans ((congrArg (fun regs : Regs => regs.get .rsp) savedRegs).trans stack)
  have original : memoryWords reduced (reduced.regs.get .rdi) = sum := by
    rw [reducedDst']
    unfold memoryWords
    rw [reducedMem]
    exact read_stored s saved _ sum savedImage
  obtain ⟨selectedWords, selectedDst, selectedStack, selectedMem, selectedLive⟩ :=
    select_effect reduced reducedLive
  rw [borrow, original, difference] at selectedWords
  have answer : outputWords selected = addResidues a b := selectedWords
  obtain ⟨writtenMem, _⟩ := stores_effect selected selectedLive
  obtain ⟨writtenRegs, _, writtenLive, _⟩ := stores_frame selected selectedLive
  have finalMemory : byteView written.mem =
      writeWords (writeWords (byteView s.mem) (s.regs.get .rdi) sum) (s.regs.get .rdi) (addResidues a b) := by
    have writtenMemory : byteView written.mem = _ := writtenMem
    rw [writtenMemory, selectedDst, reducedDst', answer, selectedMem, reducedMem, savedImage]
  have returnStack : written.regs.get .rsp = s.regs.get .rsp :=
    (congrArg (fun regs : Regs => regs.get .rsp) writtenRegs).trans (selectedStack.trans reducedStack')
  have link : written.mem.readSize .q (written.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [returnStack, byteView_read64, byteView_read64, finalMemory,
      preserved_read64 _ _ _ _ boundary.returnApart, preserved_read64 _ _ _ _ boundary.returnApart]
  change written.ms = none at writtenLive
  let cleared := X86.step zeroStatus written
  obtain ⟨clearLive, _, clearMem, clearRegs⟩ := clear_step written writtenLive
  have clearStack : cleared.regs.get .rsp = s.regs.get .rsp := by
    change (X86.step zeroStatus written).regs.get .rsp = _
    simp [clearRegs, Regs.get_set_ne, returnStack]
  have clearLink : cleared.mem.readSize .q (cleared.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [clearStack, show cleared.mem = written.mem from clearMem]
    simpa [returnStack] using link
  have running : cleared.stopped = false := by
    change (X86.step zeroStatus written).stopped = false
    simp [Cpu.stopped, clearLive]
  have last := return_effect cleared running (clearLink ▸ boundary.returnCanonical)
  unfold code body
  simp only [List.append_assoc, execute_append]
  change byteView (execute [zeroStatus, returnInstr] written).mem = _ ∧ _
  have split : execute [zeroStatus, returnInstr] written = X86.step returnInstr cleared := by
    simp only [execute, List.foldl_cons, List.foldl_nil, cleared]
  rw [split, last]
  exact ⟨by rw [clearMem]; exact finalMemory, clearLive, clearLink,
    by rw [Regs.get_set_same, clearStack], by simp [cleared, clearRegs, Regs.get_set_ne, Regs.get_set_same]⟩

end Crypto.BlsFpAdd.X86_64.Standard
