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

open Crypto.X86_64 (DataByte)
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

end Crypto.Ed25519.PointMul.X86_64
