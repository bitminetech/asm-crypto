import Proofs.BlsFp12CyclotomicPow.X86Seed
import Proofs.BlsFp12CyclotomicPow.X86RoundCall
import Proofs.BlsFp12CyclotomicPow.X86EntryReplay

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView byteView_read)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset read8_of_cell)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside)
open Crypto.BlsFp12Conjugate.X86_64 (src dst copy_word)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append loadWord)
open Crypto.BlsFp12Mul (values element fromFp12 toFp12)
open Crypto.BlsFp12CyclotomicPow.ARM64 (seeded_fp6 canonical_values)

theorem positive_check : scalarCheck 0x23b initPositive = true := by decide +kernel

private theorem copy_word_preserves_exponent (s : Cpu) (live : s.ms = none) :
    (execute copyWord s).regs.get .r12 = s.regs.get .r12 := by
  change (step ⟨.lea .q .rdx (fromReg .rdx 8), 4⟩
    (step ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩
      (step ⟨.mov .q (.mem (fromReg .rdx 0)) (.reg .rax), 3⟩
        (step ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 0)), 3⟩ s)))).regs.get .r12 = _
  rw [step_mov_reg_mem .q .rax _ live rfl, step_mov_mem_reg .q _ .rax (by exact live) rfl,
    Crypto.BlsFp2Neg.X86_64.lea_reg _ .rcx .rcx 8 4 (by exact live),
    Crypto.BlsFp2Neg.X86_64.lea_reg _ .rdx .rdx 8 4 (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, Value.writeView_q, Cpu.setRip, Cpu.getReg]

theorem copy_preserves_exponent (s : Cpu) (live : s.ms = none) (n : Nat) :
    (execute (List.replicate n copyWord).flatten s).ms = none ∧
      (execute (List.replicate n copyWord).flatten s).regs.get .r12 = s.regs.get .r12 := by
  induction n with
  | zero => exact ⟨live, rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    exact ⟨(copy_word _ ih.1).2.2.2.2.1, (copy_word_preserves_exponent _ ih.1).trans ih.2⟩

private theorem copy_word_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (readable : ∀ j < 8, canonical (src s + BitVec.ofNat 64 j) = true ∧ a.readable (src s + BitVec.ofNat 64 j))
    (writable : ∀ j < 8, canonical (dst s + BitVec.ofNat 64 j) = true ∧ a.writable (dst s + BitVec.ofNat 64 j)) :
    Grants a copyWord s := by
  refine ⟨⟨[⟨false, src s, 8⟩], ?_, ?_⟩, ⟨[⟨true, dst s, 8⟩], ?_, ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · simp [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, loadWord, fromReg,
      Ea.addr, Ea.offset, src]
  · intro acc here p hit
    obtain rfl := List.mem_singleton.mp here
    obtain ⟨j, fits, rfl⟩ := hit
    exact readable j fits
  · have address : (step (loadWord .rax .rcx 0 3) s).regs.get .rdx = dst s := by
      unfold loadWord
      rw [step_mov_reg_mem .q .rax _ live rfl]
      simp (config := {decide := true}) [Regs.get_set_ne, dst, Cpu.getReg]
    change observed (step (loadWord .rax .rcx 0 3) s) (Crypto.Poly1305.X86_64.saveWord .rdx 0 .rax 3) = _
    simp [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Crypto.Poly1305.X86_64.saveWord, fromReg, Ea.addr, Ea.offset, address]
    exact address
  · intro acc here p hit
    obtain rfl := List.mem_singleton.mp here
    obtain ⟨j, fits, rfl⟩ := hit
    exact writable j fits

private theorem word_next (p : Val) (i j : Nat) :
    p + 8#64 + BitVec.ofNat 64 (8 * i + j) = p + BitVec.ofNat 64 (8 * (i + 1) + j) := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  congr 2
  omega

private theorem copy_grants (a : Authority) (s : Cpu) (live : s.ms = none) (n : Nat)
    (readable : ∀ i < n, ∀ j < 8, canonical (src s + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.readable (src s + BitVec.ofNat 64 (8 * i + j)))
    (writable : ∀ i < n, ∀ j < 8, canonical (dst s + BitVec.ofNat 64 (8 * i + j)) = true ∧
      a.writable (dst s + BitVec.ofNat 64 (8 * i + j))) :
    Grants a (List.replicate n copyWord).flatten s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, grants_append]
    refine ⟨copy_word_grants a s live ?_ ?_, ih (execute copyWord s) (copy_word _ live).2.2.2.2.1 ?_ ?_⟩
    · intro j h; simpa using readable 0 (by omega) j h
    · intro j h; simpa using writable 0 (by omega) j h
    · intro i hi j hj
      have srcNext := (copy_word s live).2.1
      change src (execute copyWord s) = src s + 8#64 at srcNext
      rw [srcNext, word_next]
      exact readable (i + 1) (by omega) j hj
    · intro i hi j hj
      have dstNext := (copy_word s live).2.2.1
      change dst (execute copyWord s) = dst s + 8#64 at dstNext
      rw [dstNext, word_next]
      exact writable (i + 1) (by omega) j hj

structure PositiveResult (initial out : Cpu) : Prop where
  state : Running initial out
  pc : out.rip = initial.rip + 0x632#64
  value : values (byteView out.mem) (resultRegion initial).base = fromFp12 (baseValue initial)

theorem positive_run {base : Val} (c : Invocation base) (s : Cpu) (ready : Running c.cpu s)
    (pc : s.rip = c.cpu.rip + 0x23b#64) :
    Path c.cpu c.authority s (observations initPositive s) (execute initPositive s) ∧
      PositiveResult c.cpu (execute initPositive s) := by
  let mid := execute [positiveLoad, outAddress] s
  have args := positive_args s ready.live
  have srcPtr : src mid = (baseRegion c.cpu).base := by
    change (execute _ s).regs.get .rcx = _
    rw [args]
    simpa (config := {decide := true}) [Regs.get_set_ne] using ready.pointers.operand
  have into : dst mid = (resultRegion c.cpu).base := by
    change (execute _ s).regs.get .rdx = _
    rw [args]
    simpa using ready.pointers.output
  have mem : mid.mem = s.mem := by change (execute _ s).mem = _; rw [args]
  have live : mid.ms = none := by change (execute _ s).ms = _; rw [args]; exact ready.live
  have srcRegion : copiedRegion (src mid) 72 = baseRegion c.cpu := by rw [srcPtr]; rfl
  have dstRegion : copiedRegion (dst mid) 72 = resultRegion c.cpu := by rw [into]; rfl
  have copied := copy_prefix mid live 72 (dstRegion.symm ▸ c.resultValid) (srcRegion.symm ▸ c.baseValid)
    (.inr (by rw [dstRegion, srcRegion]; exact c.resultBase)) 72 (by decide)
  have grants : Grants c.authority initPositive s := by
    rw [initPositive, grants_append]
    refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, copy_grants _ mid live 72 ?_ ?_⟩
    · intro j hj i hi
      rw [srcPtr]
      apply c.readBase _ (caller_region_contains_offset _ c.baseValid _ _)
      change 8 * j + i < 576
      omega
    · intro j hj i hi
      rw [into]
      apply c.writeResult _ (caller_region_contains_offset _ c.resultValid _ _)
      change 8 * j + i < 576
      omega
  have final : execute initPositive s = execute (List.replicate 72 copyWord).flatten mid :=
    execute_append _ _ _
  have running : (execute initPositive s).ms = none := by rw [final]; exact copied.live
  have native := scalar_observations positive_check pc grants running (ready.context.placed c)
  have byteCopy : byteView (execute initPositive s).mem =
      BlsFp12Conjugate.copyWords (byteView s.mem) (resultRegion c.cpu).base (baseRegion c.cpu).base 72 := by
    rw [final, copied.memory, srcPtr, into, mem]
  have byte (p : Val) (h : ¬(resultRegion c.cpu).Contains p) :
      (execute initPositive s).mem.read p = s.mem.read p := by
    rw [← byteView_read, ← byteView_read, byteCopy]
    have valid : (copiedRegion (resultRegion c.cpu).base 72).Valid := c.resultValid
    exact read8_of_cell _ (copied_outside _ _ _ _ valid _ h)
  have context := ready.context.keep (fun p _ h => byte p h)
    (fun p h => byte p (fun hit => c.stackResult p ⟨savedArea_inside c p h, hit⟩))
  have savedArg (r : GPR) (srcPtr : r ≠ .rcx) (into : r ≠ .rdx) : mid.regs.get r = s.regs.get r := by
    change (execute _ s).regs.get r = _
    rw [args]
    simp [Regs.get_set_ne, srcPtr, into, Ne.symm srcPtr, Ne.symm into]
  have exponentSame := (copy_preserves_exponent mid live 72).2
  have pointers : Pointers c.cpu (execute initPositive s) := by
    rw [final]
    exact ⟨copied.dstSaved.trans ((savedArg .rbx (by decide) (by decide)).trans ready.pointers.output),
      copied.srcSaved.trans ((savedArg .rbp (by decide) (by decide)).trans ready.pointers.operand),
      exponentSame.trans ((savedArg .r12 (by decide) (by decide)).trans ready.pointers.word),
      copied.stack.trans ((savedArg .rsp (by decide) (by decide)).trans ready.pointers.stack)⟩
  have same : values (byteView (execute initPositive s).mem) (resultRegion c.cpu).base =
      values (byteView s.mem) (baseRegion c.cpu).base := by
    rw [byteCopy]
    unfold values
    have low := seeded_fp6 (byteView s.mem) (resultRegion c.cpu).base (baseRegion c.cpu).base 0 (by decide)
    have high := seeded_fp6 (byteView s.mem) (resultRegion c.cpu).base (baseRegion c.cpu).base 36 (by decide)
    let mem := BlsFp12Conjugate.copyWords (byteView s.mem) (resultRegion c.cpu).base (baseRegion c.cpu).base 72
    have low' : BlsFp6Neg.readFp6 mem (resultRegion c.cpu).base =
        BlsFp6Neg.readFp6 (byteView s.mem) (baseRegion c.cpu).base := by simpa [mem] using low
    have high' : BlsFp6Neg.readFp6 mem ((resultRegion c.cpu).base + 288#64) =
        BlsFp6Neg.readFp6 (byteView s.mem) ((baseRegion c.cpu).base + 288#64) := high
    rw [low', high']
  have val := same.trans (canonical_values _ _ (ready.context.baseCanonical c))
  rw [ready.context.baseValue c] at val
  refine ⟨by simpa using Path.wrapper native (.nil _), ⟨⟨context, running, pointers⟩, ?_, ?_⟩⟩
  · rw [final, copied.pc, show mid.rip = s.rip + 7#64 by unfold mid; rw [args], pc]
    simp only [BitVec.add_assoc]
    rfl
  · exact val

end Crypto.BlsFp12CyclotomicPow.X86_64
