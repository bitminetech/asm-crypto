import Proofs.SHA512Block.X86SeedFinalImages
import Proofs.SHA512Block.X86BlockPublicReplay
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)

def digestAddress (s : Cpu) (i : Nat) := s.regs.get .rbx + BitVec.ofNat 64 (8*i)
def digestTarget (s : Cpu) (i : Nat) := s.regs.get .rbp + BitVec.ofNat 64 (8*i)
def digestValue (s : Cpu) (i : Nat) := Value.bswap .q (s.mem.readSize .q (digestAddress s i))

private def readDigest (i : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (atBase .rbx (BitVec.ofNat 64 (8*i))), if i = 0 then 3 else 4⟩
private def swapDigest : Instr := ⟨.bswap .q .rax, 3⟩
private def writeDigest (i : Nat) : Instr := ⟨.mov .q (atBase .rbp (BitVec.ofNat 64 (8*i))) (.reg .rax), 4⟩

private theorem readDigest_effect (s : Cpu) (i : Nat) (live : s.ms = none) :
    step (readDigest i) s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (digestAddress s i))
      rip := s.rip + BitVec.ofNat 64 (if i = 0 then 3 else 4)} := by
  unfold readDigest
  rw [Crypto.Poly1305.X86_64.step_mov _ _ _ _ live rfl rfl]
  simp [atBase, digestAddress, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, Ea.addr, Ea.offset]

private theorem swapDigest_effect (s : Cpu) (live : s.ms = none) :
    step swapDigest s = {s with
      regs := s.regs.set .rax (Value.bswap .q (s.regs.get .rax))
      rip := s.rip + 3#64} := by
  simp [swapDigest, step, Cpu.stopped, live, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc_q, Value.writeView_q]

private theorem writeDigest_effect (s : Cpu) (i : Nat) (live : s.ms = none) :
    step (writeDigest i) s = {s with
      mem := s.mem.writeSize .q (digestTarget s i) (s.regs.get .rax)
      rip := s.rip + 4#64} := by
  unfold writeDigest
  rw [Crypto.Poly1305.X86_64.step_mov _ _ _ _ live rfl rfl]
  simp [atBase, digestTarget, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip,
    Value.trunc_q, Ea.addr, Ea.offset]

structure DigestWordView (s out : Cpu) (i : Nat) : Prop where
  memory : out.mem = s.mem.writeSize .q (digestTarget s i) (digestValue s i)
  dst : out.regs.get .rbp = s.regs.get .rbp
  ctx : out.regs.get .rbx = s.regs.get .rbx
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none

theorem digestWord_effect (s : Cpu) (i : Nat) (live : s.ms = none) :
    DigestWordView s (run (finalDigestWord i) s) i := by
  let a := step (readDigest i) s
  let b := step swapDigest a
  have first := readDigest_effect s i live
  have second := swapDigest_effect a (by rw [show a = _ from first]; exact live)
  have third := writeDigest_effect b i (by rw [show b = _ from second, show a = _ from first]; exact live)
  have shape : run (finalDigestWord i) s = step (writeDigest i) b := rfl
  rw [shape, third, show b = _ from second, show a = _ from first]
  constructor <;> simp [digestTarget, digestValue, Regs.get_set_ne, Regs.get_set_same, live]

def digestPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => run (finalDigestWord n) (digestPrefix s n)

structure DigestView (s out : Cpu) (n : Nat) : Prop where
  memory : byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rbp) (digestValue s) n
  dst : out.regs.get .rbp = s.regs.get .rbp
  ctx : out.regs.get .rbx = s.regs.get .rbx
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none

set_option maxRecDepth 8192 in
theorem digestPrefix_effect (s : Cpu) (live : s.ms = none)
    (separate : ∀ i j : Fin 8, 64 ≤ (digestAddress s i.val + BitVec.ofNat 64 j.val - s.regs.get .rbp).toNat)
    (n : Nat) (bound : n ≤ 8) : DigestView s (digestPrefix s n) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, live⟩
  | succ n ih =>
    let mid := digestPrefix s n
    let next := run (finalDigestWord n) mid
    have prior := ih (by omega)
    have step := digestWord_effect mid n prior.live
    have addr : digestAddress mid n = digestAddress s n := by rw [digestAddress, digestAddress, prior.ctx]
    have value : digestValue mid n = digestValue s n := by
      unfold digestValue
      rw [addr, byteView_read64, byteView_read64, prior.memory]
      congr 1
      apply read64_eq_of_cells
      intro j
      exact writeWords_outside _ _ _ _ _ ((show 8*n ≤ 64 by omega).trans (separate ⟨n, by omega⟩ j))
    change DigestView s next (n+1)
    refine ⟨?_, step.dst.trans prior.dst, step.ctx.trans prior.ctx, step.stack.trans prior.stack, step.live⟩
    rw [step.memory, byteView_write64, prior.memory, value, digestTarget, prior.dst]
    rfl

private theorem digest_code_prefix (s : Cpu) (n : Nat) :
    run ((List.range n).flatMap finalDigestWord) s = digestPrefix s n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, run, List.foldl_append, digestPrefix, ← ih]

theorem finalEmit_live (s : Cpu) (live : s.ms = none) : (run finalEmitCode s).ms = none := by
  rw [finalEmitCode, digest_code_prefix]
  have prefixLive (n : Nat) : (digestPrefix s n).ms = none := by
    induction n with
    | zero => exact live
    | succ n ih => exact (digestWord_effect (digestPrefix s n) n ih).live
  exact prefixLive 8

theorem finalEmit_effect (s : Cpu) (live : s.ms = none)
    (separate : ∀ i j : Fin 8, 64 ≤ (digestAddress s i.val + BitVec.ofNat 64 j.val - s.regs.get .rbp).toNat) :
    DigestView s (run finalEmitCode s) 8 := by
  rw [finalEmitCode, digest_code_prefix]
  exact digestPrefix_effect s live separate 8 (by decide)

open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

private def digestWordEvents (i : Nat) (pc src dst : Val) : List Event :=
  [(pc, readDigest i, [⟨false, src, 8⟩]),
    (pc + BitVec.ofNat 64 (if i = 0 then 3 else 4), swapDigest, []),
    (pc + BitVec.ofNat 64 (if i = 0 then 3 else 4) + 3#64, writeDigest i, [⟨true, dst, 8⟩])]

set_option maxRecDepth 8192 in
private theorem digestWord_observed (s : Cpu) (i : Nat) (live : s.ms = none) :
    blockObservation (finalDigestWord i) s = digestWordEvents i s.rip (digestAddress s i) (digestTarget s i) := by
  let a := step (readDigest i) s
  let b := step swapDigest a
  have first : a = _ := readDigest_effect s i live
  have second : b = _ := swapDigest_effect a (by rw [first]; exact live)
  change ([(s.rip, readDigest i, (localAccesses s (readDigest i)).getD []), (a.rip, swapDigest, []),
    (b.rip, writeDigest i, (localAccesses b (writeDigest i)).getD [])] : List Event) = _
  rw [second, first]
  simp [digestWordEvents, readDigest, swapDigest, writeDigest, atBase, digestAddress, digestTarget,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne]

private theorem digestWord_pc (s : Cpu) (i : Nat) (live : s.ms = none) :
    (run (finalDigestWord i) s).rip = s.rip + BitVec.ofNat 64 (if i = 0 then 3 else 4) + 3#64 + 4#64 := by
  let a := step (readDigest i) s
  let b := step swapDigest a
  have first : a = _ := readDigest_effect s i live
  have second : b = _ := swapDigest_effect a (by rw [first]; exact live)
  have third := writeDigest_effect b i (by rw [second, first]; exact live)
  change (step (writeDigest i) b).rip = _
  rw [third, second, first]

theorem finalEmit_pc (s : Cpu) (live : s.ms = none) :
    (run finalEmitCode s).rip = s.rip + 87#64 := by
  have prefixShape (n : Nat) :
      (digestPrefix s n).rip = s.rip + BitVec.ofNat 64 (11 * n - 1) ∧ (digestPrefix s n).ms = none := by
    induction n with
    | zero => exact ⟨by simp [digestPrefix], live⟩
    | succ n ih =>
      have step := digestWord_effect (digestPrefix s n) n ih.2
      have pc := digestWord_pc (digestPrefix s n) n ih.2
      refine ⟨?_, step.live⟩
      change (run (finalDigestWord n) (digestPrefix s n)).rip = _
      rw [pc, ih.1]
      by_cases first : n = 0
      · subst n
        simp only [if_pos rfl, BitVec.add_assoc]
        rfl
      · rw [if_neg first]
        have sum (p : Val) : p + BitVec.ofNat 64 (11 * n - 1) + 4#64 + 3#64 + 4#64 =
            p + BitVec.ofNat 64 (11 * (n + 1) - 1) := by
          change p + BitVec.ofNat 64 (11 * n - 1) + BitVec.ofNat 64 4 + BitVec.ofNat 64 3 + BitVec.ofNat 64 4 = _
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [show (11 * n - 1) + (4 + (3 + 4)) = 11 * (n + 1) - 1 by omega]
        exact sum s.rip
  rw [finalEmitCode, digest_code_prefix]
  exact (prefixShape 8).1

private theorem observation_append (a b : List Instr) (s : Cpu) :
    blockObservation (a ++ b) s = blockObservation a s ++ blockObservation b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, blockObservation, ih, List.foldl_cons, run]

set_option maxRecDepth 8192 in
private theorem digestPrefix_observedMatch {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (source : s.regs.get .rbx = t.regs.get .rbx)
    (target : s.regs.get .rbp = t.regs.get .rbp) (n : Nat) :
    (digestPrefix s n).rip = (digestPrefix t n).rip ∧
      (digestPrefix s n).regs.get .rbx = (digestPrefix t n).regs.get .rbx ∧
      (digestPrefix s n).regs.get .rbp = (digestPrefix t n).regs.get .rbp ∧
      (digestPrefix s n).ms = none ∧ (digestPrefix t n).ms = none ∧
      blockObservation ((List.range n).flatMap finalDigestWord) s =
        blockObservation ((List.range n).flatMap finalDigestWord) t := by
  induction n with
  | zero => exact ⟨pc, source, target, ls, lt, rfl⟩
  | succ n ih =>
    obtain ⟨line, src, dst, liveS, liveT, observed⟩ := ih
    have a := digestWord_effect (digestPrefix s n) n liveS
    have b := digestWord_effect (digestPrefix t n) n liveT
    refine ⟨?_, a.ctx.trans (src.trans b.ctx.symm), a.dst.trans (dst.trans b.dst.symm), a.live, b.live, ?_⟩
    · change (run (finalDigestWord n) (digestPrefix s n)).rip =
        (run (finalDigestWord n) (digestPrefix t n)).rip
      rw [digestWord_pc _ n liveS, digestWord_pc _ n liveT, line]
    · rw [List.range_succ, List.flatMap_append, observation_append, observation_append, observed,
        digest_code_prefix, digest_code_prefix, List.flatMap_singleton,
        digestWord_observed _ _ liveS, digestWord_observed _ _ liveT,
        line, digestAddress, digestAddress, digestTarget, digestTarget, src, dst]

private theorem digestPrefix_data (s : Cpu) (live : s.ms = none) (n : Nat) :
    ∀ a ∈ (blockObservation ((List.range n).flatMap finalDigestWord) s).flatMap (fun e => e.2.2),
      ∃ i < n, a = ⟨false, digestAddress s i, 8⟩ ∨ a = ⟨true, digestTarget s i, 8⟩ := by
  have keep (n : Nat) : (digestPrefix s n).ms = none ∧
      (digestPrefix s n).regs.get .rbx = s.regs.get .rbx ∧
      (digestPrefix s n).regs.get .rbp = s.regs.get .rbp := by
    induction n with
    | zero => exact ⟨live, rfl, rfl⟩
    | succ n ih =>
      have h := digestWord_effect (digestPrefix s n) n ih.1
      exact ⟨h.live, h.ctx.trans ih.2.1, h.dst.trans ih.2.2⟩
  induction n with
  | zero => simp [blockObservation]
  | succ n ih =>
    intro a seen
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, observation_append,
      digest_code_prefix, List.flatMap_append, List.mem_append] at seen
    rcases seen with early | last
    · obtain ⟨i, bound, event⟩ := ih a early
      exact ⟨i, by omega, event⟩
    · have h := keep n
      rw [digestWord_observed _ _ h.1] at last
      simp only [digestWordEvents, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.cons_append,
        List.mem_cons, List.mem_nil_iff, or_false] at last
      have src : digestAddress (digestPrefix s n) n = digestAddress s n := by rw [digestAddress, h.2.1]; rfl
      have dst : digestTarget (digestPrefix s n) n = digestTarget s n := by rw [digestTarget, h.2.2]; rfl
      rw [src, dst] at last
      exact ⟨n, by omega, last⟩

theorem finalEmit_data (s : Cpu) (live : s.ms = none) :
    ∀ a ∈ (blockObservation finalEmitCode s).flatMap (fun e => e.2.2),
      ∃ i < 8, a = ⟨false, digestAddress s i, 8⟩ ∨ a = ⟨true, digestTarget s i, 8⟩ :=
  digestPrefix_data s live 8

theorem finalEmit_observedMatch {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (source : s.regs.get .rbx = t.regs.get .rbx)
    (target : s.regs.get .rbp = t.regs.get .rbp) :
    blockObservation finalEmitCode s = blockObservation finalEmitCode t :=
  (digestPrefix_observedMatch ls lt pc source target 8).2.2.2.2.2

end Crypto.SHA512Block.X86_64
