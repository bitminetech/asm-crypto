import Proofs.ModularAdd.X86ModulusEffect

namespace Crypto.P256.ModAdd.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.X86_64 (byteView byteView_read64)

private theorem words_eq {a b : Words} (h0 : a.low = b.low) (h1 : a.midLow = b.midLow)
    (h2 : a.midHigh = b.midHigh) (h3 : a.high = b.high) : a = b := by
  cases a
  cases b
  simp_all

theorem read_stored (s : Cpu) (base : Word) (v : Words) (m : Mem)
    (write : byteView m = writeLimbs (byteView s.mem) base v) : readLimbs m base = v := by
  have hit (i : Fin 4) : (byteView m).read64 (base + BitVec.ofNat 64 (8 * i.val)) = wordAt v i.val := by
    rw [write, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  apply words_eq
  · simpa [readLimbs, wordAt] using hit 0
  · simpa [readLimbs, wordAt] using hit 1
  · simpa [readLimbs, wordAt] using hit 2
  · simpa [readLimbs, wordAt] using hit 3

theorem read_unmodified (m : Arm64.Memory) (output source : Word) (v : Words)
    (separate : ∀ i : Fin 8, 32 ≤ (source + BitVec.ofNat 64 i.val - output).toNat) :
    (writeLimbs m output v).read64 source = m.read64 source :=
  read64_eq_of_cells _ (fun i => writeWords_outside m output (wordAt v) 4 _ (separate i))

theorem keep_modulus (s : Cpu) (m : Mem) (v : Words)
    (write : byteView m = writeLimbs (byteView s.mem) (s.regs.get .rdi) v)
    (separate : ∀ i : Fin 32, 32 ≤ (s.regs.get .rcx + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat) :
    readLimbs m (s.regs.get .rcx) = readLimbs s.mem (s.regs.get .rcx) := by
  have agree (off : Nat) (fits : off + 8 ≤ 32) :
      (byteView m).read64 (s.regs.get .rcx + BitVec.ofNat 64 off) =
      (byteView s.mem).read64 (s.regs.get .rcx + BitVec.ofNat 64 off) := by
    rw [write]
    apply read_unmodified
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact separate ⟨off + i.val, by have := i.isLt; omega⟩
  apply words_eq
  · simpa [readLimbs] using agree 0 (by decide)
  · simpa [readLimbs] using agree 8 (by decide)
  · simpa [readLimbs] using agree 16 (by decide)
  · simpa [readLimbs] using agree 24 (by decide)

attribute [local irreducible] loadsAdd saveResult subtractModulus selectResult

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem serial_effect (s : Cpu) (live : s.ms = none)
    (modulusSeparate : ∀ i : Fin 32, 32 ≤ (s.regs.get .rcx + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat)
    (returnSeparate : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat)
    (returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let a := readLimbs s.mem (s.regs.get .rsi)
    let b := readLimbs s.mem (s.regs.get .rdx)
    let m := readLimbs s.mem (s.regs.get .rcx)
    let output := s.regs.get .rdi
    let out := execute code s
    byteView out.mem = writeLimbs (writeLimbs (byteView s.mem) output (addLimbs a b).1)
        output (selectLimbs a b m) ∧ out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      ∀ r ∉ .rsp :: coreClobbered, out.regs.get r = s.regs.get r := by
  let a := readLimbs s.mem (s.regs.get .rsi)
  let b := readLimbs s.mem (s.regs.get .rdx)
  let m := readLimbs s.mem (s.regs.get .rcx)
  let output := s.regs.get .rdi
  let sum := addLimbs a b
  let reduced := subLimbs sum.1 m
  let added := execute loadsAdd s
  let saved := execute saveResult added
  let subtracted := execute subtractModulus saved
  let chosen := execute selectResult subtracted
  let body := execute saveResult chosen
  obtain ⟨sumValue, sumCarry, addMem, addLive, addRegs⟩ := add_effect s live
  obtain ⟨savedMem, savedRegs, _, savedLive⟩ := stores_effect added addLive
  have savedRegisters (r : GPR) (kept : r ∉ coreClobbered) : saved.regs.get r = s.regs.get r := by
    rw [savedRegs]
    exact addRegs r kept
  have saveCarry : saved.regs.get .rax = BitVec.ofNat 64 sum.2.toNat := by
    rw [savedRegs]
    exact sumCarry
  have saveValue : limbsInRegisters saved = sum.1 := by
    unfold limbsInRegisters
    rw [savedRegs]
    exact sumValue
  have savedMemory : byteView saved.mem = writeLimbs (byteView s.mem) output sum.1 := by
    rw [savedMem, addMem, addRegs .rdi (by simp [coreClobbered]), sumValue]
  have modValue : readLimbs saved.mem (saved.regs.get .rcx) = m := by
    rw [savedRegisters .rcx (by simp [coreClobbered])]
    exact keep_modulus s saved.mem sum.1 savedMemory modulusSeparate
  obtain ⟨subValue, subCarry, subMem, subLive, subRegs⟩ := subtraction_effect saved savedLive sum.2 saveCarry
  rw [saveValue, modValue] at subValue subCarry
  have subRegisters (r : GPR) (kept : r ∉ coreClobbered) : subtracted.regs.get r = s.regs.get r :=
    (subRegs r kept).trans (savedRegisters r kept)
  have original : readLimbs subtracted.mem (subtracted.regs.get .rdi) = sum.1 := by
    rw [subMem, subRegisters .rdi (by simp [coreClobbered])]
    exact read_stored s output sum.1 saved.mem savedMemory
  obtain ⟨result, chooseMem, chooseLive, chooseRegs⟩ := select_effect subtracted subLive
  rw [subCarry, original, subValue] at result
  have finalValue : limbsInRegisters chosen = selectLimbs a b m := by
    simp only [decide_eq_true_eq] at result
    exact result
  have chosenRegisters (r : GPR) (kept : r ∉ coreClobbered) : chosen.regs.get r = s.regs.get r :=
    (chooseRegs r kept).trans (subRegisters r kept)
  obtain ⟨bodyMem, bodyRegs, _, bodyLive⟩ := stores_effect chosen chooseLive
  rw [chosenRegisters .rdi (by simp [coreClobbered]), finalValue, chooseMem, subMem, savedMemory] at bodyMem
  have stack : body.regs.get .rsp = s.regs.get .rsp := by
    rw [bodyRegs]
    exact chosenRegisters .rsp (by simp [coreClobbered])
  have returnWord : body.mem.readSize .q (body.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stack, byteView_read64, byteView_read64, bodyMem,
      read_unmodified _ _ _ _ returnSeparate, read_unmodified _ _ _ _ returnSeparate]
  change body.ms = none at bodyLive
  have ready : body.stopped = false := by simp [Cpu.stopped, bodyLive]
  have last := return_effect body ready (returnWord ▸ returns)
  have finish : execute code s = step returnInstr body := by
    simp only [code, execute, List.foldl_append, List.foldl_cons, List.foldl_nil, body, chosen, subtracted, saved, added]
  dsimp only
  rw [finish, last]
  refine ⟨bodyMem, bodyLive, returnWord, by simp [Regs.get_set_same, stack], ?_⟩
  intro r outside
  simp only [List.mem_cons, not_or] at outside
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm outside.1), bodyRegs]
  exact chosenRegisters r outside.2

end Crypto.P256.ModAdd.X86_64
