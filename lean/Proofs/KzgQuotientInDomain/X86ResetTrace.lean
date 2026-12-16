import Proofs.KzgQuotientInDomain.X86Invert

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord word_grant zeroStatus zero_status_step)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.Poly1305.X86_64 (localAccesses saveWord save_word_effect)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq)

theorem clear_form :
    clear = [zeroStatus,saveWord .rbx 0 .rax 3,saveWord .rbx 8 .rax 4,saveWord .rbx 16 .rax 4,
    saveWord .rbx 24 .rax 4,⟨.mov .q (.mem (Crypto.ChaCha20.X86_64.fromReg .rsp 32#64)) (.imm 0#64),9⟩] := by
  decide +kernel

theorem clear_grants (s : Cpu) (auth : Authority) (live : s.ms = none)
    (w : ∀ j < 4, WriteWord auth (s.regs.get .rbx + BitVec.ofNat 64 (8*j)))
    (cell : WriteWord auth (counter s)) :
    DataGrants auth clear s := by
  rw [clear_form]
  refine ⟨⟨[],rfl,by simp⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 0 (by decide))⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 1 (by decide))⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 2 (by decide))⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 3 (by decide))⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ cell⟩,trivial⟩
  all_goals
    rw [zero_status_step _ live]
    try rw [save_word_effect _ _ 0 _ _ (by exact live)]
    try rw [save_word_effect _ _ 8 _ _ (by exact live)]
    try rw [save_word_effect _ _ 16 _ _ (by exact live)]
    try rw [save_word_effect _ _ 24 _ _ (by exact live)]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,saveWord,Crypto.ChaCha20.X86_64.fromReg,
      Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,counter]

theorem clear_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (pc : s.rip = t.rip) (dst : s.regs.get .rbx = t.regs.get .rbx) :
    parentTrace clear s = parentTrace clear t ∧ (parentTrace clear s).length ≤ 6 := by
  rw [clear_form]
  simp only [parentTrace,observes_eq]
  rw [zero_status_step _ ls,zero_status_step _ lt,
    save_word_effect _ _ 0 _ _ (by exact ls),
    save_word_effect _ _ 8 _ _ (by exact ls),
    save_word_effect _ _ 16 _ _ (by exact ls),
    save_word_effect _ _ 24 _ _ (by exact ls),
    save_word_effect _ _ 0 _ _ (by exact lt),
    save_word_effect _ _ 8 _ _ (by exact lt),
    save_word_effect _ _ 16 _ _ (by exact lt),
    save_word_effect _ _ 24 _ _ (by exact lt)]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,saveWord,Crypto.ChaCha20.X86_64.fromReg,
    Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,pc,dst,zeroStatus,sp]

variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

def clearEvents (s : Cpu) := parentTrace clear s
def reset (s : Cpu) := execute clear s

theorem reset_trace (h : Running c s) (g : Running d t) (same : Public c d)
    (pc : s.rip = t.rip) : clearEvents s = clearEvents t ∧ (clearEvents s).length ≤ 6 := by
  have out : s.regs.get .rbx = t.regs.get .rbx :=
    h.regs.dest.trans ((congrArg Request.result same.req).trans g.regs.dest.symm)
  have sp : s.regs.get .rsp = t.regs.get .rsp :=
    h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  exact clear_public s t h.live g.live sp pc out

theorem Running.write_counter (r : Running c s) : WriteWord c.auth (counter s) := by
  have a := r.active.ready
  have z := space a.layout
  rw [r.regs.counter_eq]
  intro j hj
  exact a.write _ (.inl (z.inside _ (Crypto.ARM64.Imported.caller_region_contains_offset _ z.valid j hj)))

theorem reset_path (r : Running c s) (pc : s.rip = link c.base .batch) :
    c.Path s (clearEvents s) (reset s) := by
  have a := r.active.ready

  refine Walk.main (fragment_replay (fragments _).clearOK pc a.code a.rights
    (clear_grants s _ r.live ?_ r.write_counter) (clear_effect s r.live).2.2.2)
  rw [r.regs.dest]
  have atDest : (request c.entry).result = c.req.dest.base := rfl
  rw [atDest]
  exact a.writable a.layout.result.toBlock fun _ hp => .inr (.inr hp)

end Crypto.Kzg.QuotientInDomain.X86_64
