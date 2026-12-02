import Proofs.AES128CTR.X86ExpandCalls

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ARM64.Imported (region_store_delta bv_add_sub_add_left)

def SubWordKept (r : GPR) : Prop := r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13

structure OutsideSubWord (s : Cpu) (p : Val) : Prop where
  buffer : 64 ≤ (p - subWordBuffer s).toNat
  stack : 360 ≤ (p - (s.regs.get .rsp - 360#64)).toNat

structure SubWordPhaseResult (s out : Cpu) (value : Planes 64 → Planes 64) (ret : Val) : Prop where
  data : encryptReadPlanes out (subWordBuffer s) = value (encryptReadPlanes s (subWordBuffer s))
  regs : ∀ r, SubWordKept r → out.regs.get r = s.regs.get r
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none
  pc : out.rip = ret
  frame : ∀ p, OutsideSubWord s p → out.mem.read p = s.mem.read p

private theorem caller_kept_arguments (r : GPR) (kept : SubWordKept r) : r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .rsp := by
  rcases kept with rfl | rfl | rfl | rfl <;> decide

private theorem subword_outside_link (s : Cpu) (i j : Fin 8) :
    8 ≤ (laneAddress (subWordBuffer s) i + BitVec.ofNat 64 j.val - encryptCallStack s).toNat := by
  unfold laneAddress subWordBuffer encryptCallStack
  rw [BitVec.sub_eq_add_neg (s.regs.get .rsp) 8#64, BitVec.add_assoc, BitVec.add_assoc, bv_add_sub_add_left,
    BitVec.sub_eq_add_neg, BitVec.neg_neg, ← show BitVec.ofNat 64 176 = 176#64 from rfl,
    ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  have fit : 176 + (8 * i.val + j.val) + 8 < 2 ^ 64 := by have := i.isLt; have := j.isLt; omega
  rw [Nat.mod_eq_of_lt fit]
  omega

def subWordTransposeSite (inverse : Bool) : SubWordCall := if inverse then .inverse else .forward

def subWordTranspose (s : Cpu) (inverse : Bool) : Cpu :=
  executeBitslice (enterSubWordCall s (subWordTransposeSite inverse))

def subWordSubstitution (s : Cpu) : Cpu := executeSbox (enterSubWordCall s .substitution)

set_option maxRecDepth 8192 in
theorem subword_transpose_effect (base : Val) (s : Cpu) (inverse : Bool) (live : s.ms = none)
    (pc : s.rip = expandPC base (subWordTransposeSite inverse).offset)
    (code : canonical (encryptBitslicePC base) = true)
    (ret : canonical (expandPC base (subWordTransposeSite inverse).next) = true)
    (access : EncryptBitsliceAccess base (enterSubWordCall s (subWordTransposeSite inverse))) :
    SubWordPhaseResult s (subWordTranspose s inverse) (if inverse then unbitslice else bitslice)
      (expandPC base (subWordTransposeSite inverse).next) := by
  let site := subWordTransposeSite inverse
  let ready := enterSubWordCall s site
  have dest : base + BitVec.ofNat 64 site.callee = encryptBitslicePC base := by cases inverse <;> rfl
  obtain ⟨called, data, mode, kept⟩ := enter_subword_call_effect base s site live pc (by rwa [dest])
  have call : EncryptCallEffect s ready (expandPC base site.next) (encryptBitslicePC base) := by
    rw [← dest]
    exact called
  have flag : ready.regs.get .rsi = if inverse then 1#64 else 0#64 := by rw [mode]; cases inverse <;> rfl
  obtain ⟨value, resume, sp, running, nonvolatile, frame⟩ :=
    encrypt_bitslice_call base s ready (subWordBuffer s) (expandPC base site.next) inverse call data flag access ret
      (subword_outside_link s)
  have valid : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by rwa [call.link]
  obtain ⟨_, _, _, r12, r13, _, _, _, _⟩ := bitslice_leaf_effect ready base call.live call.pc
    access.branches access.literals access.workspace valid
  refine ⟨value, ?_, sp, running, resume, ?_⟩
  · intro r rKeep
    obtain ⟨a, b, c⟩ := caller_kept_arguments r rKeep
    have same : (subWordTranspose s inverse).regs.get r = ready.regs.get r := by
      rcases rKeep with rfl | rfl | rfl | rfl
      · exact nonvolatile .rbx (Or.inl rfl)
      · exact nonvolatile .rbp (Or.inr rfl)
      · exact r12
      · exact r13
    exact same.trans (kept r a b c)
  · intro p away
    exact frame p ⟨away.buffer, nested_transpose_distance _ _ away.stack⟩

set_option maxRecDepth 8192 in
theorem subword_substitution_effect (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = expandPC base SubWordCall.substitution.offset)
    (entry : canonical (base + BitVec.ofNat 64 sboxOffset) = true)
    (code : canonicalSpan (base + BitVec.ofNat 64 sboxOffset + 125#64) ((sboxOperations.map sboxSpan).sum + 29))
    (ret : canonical (expandPC base SubWordCall.substitution.next) = true)
    (access : SboxLeafSeparation (enterSubWordCall s .substitution)) :
    SubWordPhaseResult s (subWordSubstitution s) substitute (expandPC base SubWordCall.substitution.next) := by
  let called := enterSubWordCall s .substitution
  obtain ⟨call, buffer, _, keep⟩ := enter_subword_call_effect base s .substitution live pc entry
  have target : canonical (called.mem.readSize .q (called.regs.get .rsp)) = true := by rwa [call.link]
  have code' : canonicalSpan (called.rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [call.pc]
    exact code
  obtain ⟨value, sp, link, r12, r13, _, _, running, nonvolatile, outside⟩ :=
    sbox_leaf_effect called call.live access code' target
  refine ⟨?_, ?_, ?_, running, link.trans call.link, ?_⟩
  · have original : sourcePlanes called = encryptReadPlanes s (subWordBuffer s) := by
      funext i
      unfold sourcePlanes encryptReadPlanes
      rw [buffer]
      apply Mem.readN_congr _ _ _ 8
      intro j valid
      exact call.outside _ (subword_outside_link s i ⟨j, valid⟩)
    have transformed : encryptReadPlanes (subWordSubstitution s) (subWordBuffer s) = substitute (sourcePlanes called) := by
      rw [← buffer]
      exact value
    rw [transformed, original]
  · intro r rKeep
    obtain ⟨a, b, c⟩ := caller_kept_arguments r rKeep
    have same : (subWordSubstitution s).regs.get r = called.regs.get r := by
      rcases rKeep with rfl | rfl | rfl | rfl
      · exact nonvolatile .rbx (Or.inl rfl)
      · exact nonvolatile .rbp (Or.inr rfl)
      · exact r12
      · exact r13
    exact same.trans (keep r a b c)
  · have restored := sp.trans (congrArg (· + 8#64) call.stack)
    simpa only [encryptCallStack, BitVec.sub_add_cancel] using restored
  · intro p away
    have floor : sboxStack called = s.regs.get .rsp - 360#64 := by
      rw [sboxStack, leafStack, call.stack]
      simp [encryptCallStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have slot : encryptCallStack s = (s.regs.get .rsp - 360#64) + BitVec.ofNat 64 352 := by
      simp [encryptCallStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have safe : 352 ≤ (p - sboxStack called).toNat := by rw [floor]; exact Nat.le_trans (by decide) away.stack
    exact (outside p safe (by rw [buffer]; exact away.buffer)).trans (call.outside p (by
      rw [slot]
      exact region_store_delta _ _ _ _ _ (by decide) away.stack))

end Crypto.AES128CTR.X86_64
