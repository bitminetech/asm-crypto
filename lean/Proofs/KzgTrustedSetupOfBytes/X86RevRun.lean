import Proofs.KzgTrustedSetupOfBytes.X86RevLink

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreSlot restoreEvents
  rangeEvents releaseFrame release_step pop_step)

open Crypto.BlsG1Uncompress.X86_64 (DataGrants)

open Crypto.BlsSign.X86_64.Wrapper (grants_from_events)


open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.BlsXmd.X86_64 (record record_data)

open Crypto.BlsXmd.X86_64 (rd readQ addRR)
open Crypto.KzgBitReversal (Index reversed reverseWordLoop appendBit)

open Crypto.Poly1305.X86_64 (execute_append)

structure Stable (s t : Cpu) : Prop where
  mem : t.mem = s.mem
  live : t.ms = none
  keep : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → t.regs.get r = s.regs.get r

theorem Stable.trans {s t u : Cpu} (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.mem.trans a.mem,b.live,fun r i j k m => (b.keep r i j k m).trans (a.keep r i j k m)⟩

theorem reverse_iteration {base : Val} (s : Cpu) (live : s.ms = none) (n : Fin 12)
    (count : s.regs.get .rcx = BitVec.ofNat 64 (n.val+1))
    (pc : s.rip = base+89#64) (can : canonical (base+89#64) = true) :
    let t := execute reverseBody s
    t.rip = base + (if n.val = 0 then 109#64 else 89#64) ∧ Stable s t ∧
    t.regs.get .rcx = BitVec.ofNat 64 n.val ∧ t.regs.get .rax = s.regs.get .rax >>> (1 : Nat) ∧
    t.regs.get .rsi = appendBit (s.regs.get .rax) (s.regs.get .rsi) := by
  let u := execute bitOps s
  obtain ⟨src,acc,pos,mem,active,keep⟩ := rev_bits s live
  have next : u.regs.get .rcx = BitVec.ofNat 64 (n.val+1) :=
    (keep _ (by decide) (by decide) (by decide)).trans count
  have target : canonical (u.rip-15#64) = true := by
    unfold u
    rw [pos,BitVec.add_sub_cancel,pc]
    exact can
  obtain ⟨addr,regs,m,a⟩ := decrement u active n next target
  rw [tail_ops,execute_append]
  refine ⟨?_,⟨m.trans mem,a,?_⟩,?_,?_,?_⟩
  · rw [addr]
    unfold u
    rw [pos,pc,BitVec.add_sub_cancel,BitVec.add_assoc]
    split <;> simp [BitVec.add_assoc]
  · intro r x y z w
    rw [regs,Regs.get_set_ne _ _ _ _ y.symm]
    exact keep _ w z x
  · rw [regs,Regs.get_set_same]
  · rw [regs,Regs.get_set_ne _ _ _ _ (by decide)]
    exact src
  · rw [regs,Regs.get_set_ne _ _ _ _ (by decide)]
    exact acc

def revLog (base : Val) : Nat → List Event
  | 0 => []
  | n+1 => log reverseBody (base+89) ++ revLog base n

theorem rev_length (base : Val) (n : Nat) : (revLog base n).length = 7*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [revLog,List.length_append,ih,log_length]
    change 7 + _ = _
    omega

theorem rev_run {fast : Bool} {base : Val} {auth : Authority} (n : Nat) (small : n < 12)
    (s : Cpu) (live : s.ms = none) (pc : s.rip = base+89#64)
    (count : s.regs.get .rcx = BitVec.ofNat 64 (n+1))
    (can : canonical (base+89#64) = true)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth) :
    ∃ t, LinkedReplay (arithmeticFamily fast base) auth s (revLog base (n+1)) t ∧
      t.rip = base + 109#64 ∧ Stable s t ∧
      t.regs.get .rsi = reverseWordLoop (n+1) (s.regs.get .rax) (s.regs.get .rsi) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨addr,stable,_,_,value⟩ := reverse_iteration s live ⟨0,small⟩ count pc can
    have link := arithmetic_linked (reverse_checked fast).2 pc image code
      (reverse_form _ (.inr rfl)) stable.live
    rw [pc] at link
    rw [revLog,revLog,List.append_nil]
    exact ⟨_,link,addr,stable,value⟩
  | succ n ih =>
    obtain ⟨addr,stable,k,src,acc⟩ := reverse_iteration s live ⟨n+1,small⟩ count pc can
    have link := arithmetic_linked (reverse_checked fast).2 pc image code
      (reverse_form _ (.inr rfl)) stable.live
    rw [pc] at link
    have again : (execute reverseBody s).rip = base+89#64 := by simpa using addr
    have loaded' : loaded (instructions fast) base (execute reverseBody s) := by
      unfold loaded
      rw [stable.mem]
      exact image
    obtain ⟨t,run,pos,same,out⟩ := ih (by omega) _ stable.live again k loaded'
    rw [src,acc] at out
    exact ⟨t,link.append run,pos,stable.trans same,out⟩

theorem reverse_run {fast : Bool} {base : Val} {auth : Authority}
    (s : Cpu) (live : s.ms = none) (pc : s.rip = base+79#64)
    {i : Index 12} (counter : s.regs.get .r15 = BitVec.ofNat 64 i.val)
    (can : canonical (base+89#64) = true)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth) :
    ∃ t, LinkedReplay (arithmeticFamily fast base) auth s
      (log reverseStart (base+79) ++ revLog base 12) t ∧
      t.rip = base + 109#64 ∧ Stable s t ∧ t.regs.get .rsi = BitVec.ofNat 64 (reversed 12 i).val := by
  obtain ⟨regs,pos,m,a⟩ := rev_start s live
  have link := arithmetic_linked (reverse_checked fast).1 pc image code (reverse_form _ (.inl rfl)) a
  rw [pc] at link
  have stable : Stable s (execute reverseStart s) := by
    refine ⟨m,a,?_⟩
    intro r x y _ w
    rw [regs]
    simp [Regs.get_set_ne,Ne.symm x,Ne.symm y,Ne.symm w]
  have again : (execute reverseStart s).rip = base+89#64 := by rw [pos,pc,BitVec.add_assoc]; rfl
  have loaded' : loaded (instructions fast) base (execute reverseStart s) := by
    unfold loaded
    rw [m]
    exact image
  obtain ⟨t,run,p,kept,out⟩ := rev_run 11 (by decide) _ a again (by rw [regs];rfl) can loaded' code
  rw [regs] at out
  change t.regs.get .rsi = reverseWordLoop 12 (s.regs.get .r15) 0#64 at out
  rw [counter,Series.reverse_loop] at out
  exact ⟨t,link.append run,p,stable.trans kept,out⟩

#print axioms Stable.trans
#print axioms reverse_iteration
#print axioms rev_length
#print axioms rev_run
#print axioms reverse_run

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper
