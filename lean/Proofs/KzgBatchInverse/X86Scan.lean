import Proofs.KzgBatchInverse.X86Cache

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)



open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (localAccesses loadWord load_word_effect)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq)

theorem frontTest_grants (s : Cpu) (auth : Authority) (live : s.ms = none)
    (r : ∀ j < 4, ReadWord auth (s.regs.get .r14 + BitVec.ofNat 64 (8*j))) :
    DataGrants auth testForward s := by
  rw [test_bytes.1]
  refine ⟨⟨[⟨false,_,8⟩],?_,word_grant auth false _ (r 0 (by decide))⟩,
    ⟨[⟨false,_,8⟩],?_,word_grant auth false _ (r 1 (by decide))⟩,
    ⟨[⟨false,_,8⟩],?_,word_grant auth false _ (r 2 (by decide))⟩,
    ⟨[⟨false,_,8⟩],?_,word_grant auth false _ (r 3 (by decide))⟩,
    ⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    try rw [load_word_effect _ _ _ _ _ live]
    try rw [or_mem_effect _ 8 (by exact live)]
    try rw [or_mem_effect _ 16 (by exact live)]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,foldWord,loadWord,fromReg,
      Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes]

theorem frontTest_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (src : s.regs.get .r14 = t.regs.get .r14) :
    parentTrace testForward s = parentTrace testForward t ∧ (parentTrace testForward s).length ≤ 10 := by
  rw [test_bytes.1]
  simp only [reduceInput,List.cons_append,List.nil_append,parentTrace,observes_eq]
  rw [load_word_effect _ _ _ _ _ ls,load_word_effect _ _ _ _ _ lt]
  rw [or_mem_effect _ 8 (by exact ls),
    or_mem_effect _ 16 (by exact ls),
    or_mem_effect _ 24 (by exact ls),
    or_mem_effect _ 8 (by exact lt),
    or_mem_effect _ 16 (by exact lt),
    or_mem_effect _ 24 (by exact lt)]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,foldWord,loadWord,fromReg,Ea.addr,
    Ea.offset,Regs.get_set_ne,Size.bytes,pc,src]

theorem backTest_grants (s : Cpu) (auth : Authority) (live : s.ms = none)
    (r : ∀ j < 4, ReadWord auth (s.regs.get .r14 + BitVec.ofNat 64 (8*j))) :
    DataGrants auth testBack s := by
  rw [test_bytes.2]
  refine ⟨⟨[⟨false,_,8⟩],?_,word_grant auth false _ (r 0 (by decide))⟩,
    ⟨[⟨false,_,8⟩],?_,word_grant auth false _ (r 1 (by decide))⟩,
    ⟨[⟨false,_,8⟩],?_,word_grant auth false _ (r 2 (by decide))⟩,
    ⟨[⟨false,_,8⟩],?_,word_grant auth false _ (r 3 (by decide))⟩,
    ⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    try rw [load_word_effect _ _ _ _ _ live]
    try rw [or_mem_effect _ 8 (by exact live)]
    try rw [or_mem_effect _ 16 (by exact live)]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,foldWord,loadWord,fromReg,
      Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes]

theorem backTest_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (src : s.regs.get .r14 = t.regs.get .r14) :
    parentTrace testBack s = parentTrace testBack t ∧ (parentTrace testBack s).length ≤ 10 := by
  rw [test_bytes.2]
  simp only [reduceInput,List.cons_append,List.nil_append,parentTrace,observes_eq]
  rw [load_word_effect _ _ _ _ _ ls,load_word_effect _ _ _ _ _ lt]
  rw [or_mem_effect _ 8 (by exact ls),
    or_mem_effect _ 16 (by exact ls),
    or_mem_effect _ 24 (by exact ls),
    or_mem_effect _ 8 (by exact lt),
    or_mem_effect _ 16 (by exact lt),
    or_mem_effect _ 24 (by exact lt)]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,foldWord,loadWord,fromReg,Ea.addr,
    Ea.offset,Regs.get_set_ne,Size.bytes,pc,src]

end Crypto.Kzg.BatchInverse.X86_64
