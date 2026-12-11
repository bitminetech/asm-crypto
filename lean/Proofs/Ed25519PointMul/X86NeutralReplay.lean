import Proofs.Ed25519PointMul.X86Code
import Proofs.Ed25519PublicKey.NeutralPointWords
import Proofs.Ed25519PublicKey.X86FragmentFromText
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (storeImmediate store_immediate_effect)
open Crypto.Ed25519.PublicKey (neutralWordValue)
open Crypto.Ed25519.PublicKey.X86_64 (observedDataGrants observedGrants_append)

def neutralPrefix (s : Cpu) (n : Nat) := run ((List.range n).map neutralWord) s

private theorem neutralWordCursor (s : Cpu) (i : Nat) (live : s.ms = none) :
    (step (neutralWord i) s).rip = s.rip + BitVec.ofNat 64 (if i = 0 then 8 else 9) ∧
      (step (neutralWord i) s).regs.get .rsp = s.regs.get .rsp ∧ (step (neutralWord i) s).ms = none := by
  change let after := step (storeImmediate .rsp (BitVec.ofNat 64 (8 * i)) (if i = 4 ∨ i = 8 then 1#64 else 0#64)
    (if i = 0 then 8 else 9)) s
    after.rip = _ ∧ after.regs.get .rsp = _ ∧ after.ms = _
  rw [store_immediate_effect _ _ _ _ _ live]
  exact ⟨rfl, rfl, live⟩

open Crypto.X86_64 (DataByte byteView byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

def neutralByteLength : Nat → Val
  | 0 => 0#64
  | n + 1 => neutralByteLength n + BitVec.ofNat 64 (if n = 0 then 8 else 9)

set_option maxRecDepth 8192 in
theorem neutralPrefix_admitted (s : Cpu) (auth : Authority) (n : Nat) (live : s.ms = none)
    (write : ∀ i < n, ∀ p, DataByte ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ auth.writable p) :
    observedDataGrants auth ((List.range n).map neutralWord) s ∧
      (neutralPrefix s n).rip = s.rip + neutralByteLength n ∧
      (neutralPrefix s n).regs.get .rsp = s.regs.get .rsp ∧ (neutralPrefix s n).ms = none := by
  induction n with
  | zero => exact ⟨trivial, (BitVec.add_zero _).symm, rfl, live⟩
  | succ n ih =>
    obtain ⟨prior, pc, sp, alive⟩ := ih (fun i h => write i (by omega))
    let u := neutralPrefix s n
    have next := neutralWordCursor u n alive
    have event : localAccesses u (neutralWord n) = some [⟨true, u.regs.get .rsp + BitVec.ofNat 64 (8 * n), 8⟩] := by
      simp [neutralWord, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
    have permitted : observedDataGrants auth [neutralWord n] u := by
      refine ⟨⟨_, event, ?_⟩, trivial⟩
      intro e h p fit
      rw [List.mem_singleton] at h
      subst e
      rw [show u.regs.get .rsp = _ from sp] at fit
      exact write n (by omega) p fit
    have advance : neutralPrefix s (n + 1) = X86.step (neutralWord n) u := by
      simp only [neutralPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil, run, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.range_succ, List.map_append]
      exact (observedGrants_append _ _ _ _).mpr ⟨prior, permitted⟩
    · rw [advance, next.1, show u.rip = _ from pc, BitVec.add_assoc]
      rfl
    · rw [advance]
      exact next.2.1.trans sp
    · rw [advance]
      exact next.2.2

theorem neutralEntryByteLength : neutralByteLength 16 = 143#64 := by decide +kernel

private theorem neutralWord_effect (s : Cpu) (i : Nat) (live : s.ms = none) :
    let out := step (neutralWord i) s
    out.mem = s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * i)) (neutralWordValue i) ∧
      out.regs = s.regs ∧ out.ms = none := by
  change let out := step (storeImmediate .rsp (BitVec.ofNat 64 (8 * i)) (neutralWordValue i)
    (if i = 0 then 8 else 9)) s
    out.mem = _ ∧ out.regs = _ ∧ out.ms = _
  rw [store_immediate_effect _ _ _ _ _ live]
  exact ⟨rfl, rfl, live⟩

theorem neutralPrefix_effect (s : Cpu) (n : Nat) (running : s.ms = none) :
    let out := neutralPrefix s n
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsp) neutralWordValue n ∧
      out.regs = s.regs ∧ out.ms = none := by
  induction n with
  | zero => exact ⟨rfl, rfl, running⟩
  | succ n ih =>
    let mid := neutralPrefix s n
    have shape : neutralPrefix s (n + 1) = step (neutralWord n) mid := by
      simp only [neutralPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil, run, List.foldl_append,
        List.foldl_cons, List.foldl_nil, mid]
    rw [shape]
    have actual := neutralWord_effect mid n ih.2.2
    refine ⟨?_, actual.2.1.trans ih.2.1, actual.2.2⟩
    rw [actual.1, byteView_write64, ih.1, ih.2.1]
    rfl

theorem mulIndex_effect (s : Cpu) (running : s.ms = none) :
    let out := run mulIndexCode s
    out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r12 = 255#64 := by
  change let out := step ⟨.mov .d (.reg .r12) (.imm 255#64), 6⟩ s
    out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r12 = 255#64
  rw [step_mov_reg_imm _ _ _ running]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, Value.writeView, Value.trunc]

private theorem observeAppend (a b : List Instr) (s : Cpu) :
    blockObservation (a ++ b) s = blockObservation a s ++ blockObservation b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, blockObservation, ih, run, List.foldl_cons]

private theorem neutralWordTrace {s t : Cpu} (i : Nat)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation [neutralWord i] s = blockObservation [neutralWord i] t := by
  simp [blockObservation, neutralWord, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset, pc, sp]

theorem neutralPrefix_tracePublic {s t : Cpu}
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none)
    (n : Nat) :
    blockObservation ((List.range n).map neutralWord) s = blockObservation ((List.range n).map neutralWord) t ∧
      (neutralPrefix s n).rip = (neutralPrefix t n).rip ∧
      (neutralPrefix s n).regs.get .rsp = s.regs.get .rsp ∧ (neutralPrefix t n).regs.get .rsp = t.regs.get .rsp ∧
      (neutralPrefix s n).ms = none ∧ (neutralPrefix t n).ms = none := by
  induction n with
  | zero => exact ⟨rfl, pc, rfl, rfl, liveS, liveT⟩
  | succ n ih =>
    obtain ⟨obs, rip, spS, spT, okS, okT⟩ := ih
    have nextS := neutralWordCursor (neutralPrefix s n) n okS
    have nextT := neutralWordCursor (neutralPrefix t n) n okT
    have accesses := neutralWordTrace n rip (spS.trans (stack.trans spT.symm))
    refine ⟨?_, ?_⟩
    · rw [List.range_succ, List.map_append, observeAppend, observeAppend, obs]
      exact congrArg (fun tail => blockObservation ((List.range n).map neutralWord) t ++ tail) accesses
    · simp only [neutralPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil, run, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      exact ⟨nextS.1.trans ((congrArg (fun p => p + BitVec.ofNat 64 (if n = 0 then 8 else 9)) rip).trans nextT.1.symm),
        nextS.2.1.trans spS, nextT.2.1.trans spT, nextS.2.2, nextT.2.2⟩



end Crypto.Ed25519.PointMul.X86_64
