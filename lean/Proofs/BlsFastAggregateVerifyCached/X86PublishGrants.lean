import Proofs.BlsFastAggregateVerifyCached.X86PublishFragments

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Publish

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.X86_64 (Steady src dst keyTested key_test copyWord keyMove key_move storeStatus tag_effect copy_prefix)
open Crypto.BlsFp12Conjugate (copyWords)


open Crypto.BlsKeyCacheFill.X86_64 (word_grant CopyRights copies_grants copies_public keyHead key_head)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses data_grants_append execute_append)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parent_trace_append)
open Crypto.X86_64 (byteView)

variable {s : Cpu} {a : Authority} {base : Val}

theorem tag_grants (s : Cpu) (v : Word) (write : WriteWord a (s.regs.get .r15)) :
    DataGrants a (storeStatus v) s := by
  refine ⟨⟨[⟨true,s.regs.get .r15,8⟩],?_,word_grant _ true _ write⟩,trivial⟩
  simp [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes]

theorem gate_grants (s : Cpu) (a : Authority) : DataGrants a gate s :=
  ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem good_grants (s : Cpu) (write : WriteWord a (s.regs.get .r15)) :
    DataGrants a setValid s := by
  rw [setValid,data_grants_append]
  exact ⟨tag_grants _ _ write,⟨[],rfl,by simp⟩,trivial⟩

theorem key_move_grants (s : Cpu) (live : s.ms = none)
    (b : Buffers (s.regs.get .r15+8#64) (s.regs.get .r14) 6)
    (w : CopyRights a (s.regs.get .r15+8#64) (s.regs.get .r14) 6) :
    DataGrants a keyMove s := by
  rw [keyMove,data_grants_append]
  obtain ⟨h,_,_,source,target,_⟩ := key_head s live
  exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,
    copies_grants (execute keyHead s) a (h.live.trans live) (size := 6)
      (by rw [source,target];exact b) (by rw [source,target];exact w) 6 le_rfl⟩

theorem key_grants (s : Cpu) (live : s.ms = none)
    (b : Buffers (s.regs.get .r15+8#64) (s.regs.get .r14) 6)
    (w : CopyRights a (s.regs.get .r15+8#64) (s.regs.get .r14) 6) :
    DataGrants a copyKey s := by
  have parts : copyKey = keyMove ++ gate := rfl
  rw [parts,data_grants_append]
  refine ⟨key_move_grants s live b w,?_⟩
  exact gate_grants _ _

theorem point_move_grants (s : Cpu) (live : s.ms = none)
    (b : Buffers (s.regs.get .r15+56#64) (s.regs.get .rsp + 144#64) 12)
    (w : CopyRights a (s.regs.get .r15+56#64) (s.regs.get .rsp + 144#64) 12) :
    DataGrants a pointMove s := by
  rw [pointMove,data_grants_append]
  obtain ⟨h,_,_,source,target,_⟩ := point_head s live
  exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,
    copies_grants (execute pointHead s) a (h.live.trans live) (size := 12)
      (by rw [source,target];exact b) (by rw [source,target];exact w) 12 le_rfl⟩

theorem point_grants (s : Cpu) (live : s.ms = none)
    (b : Buffers (s.regs.get .r15+56#64) (s.regs.get .rsp + 144#64) 12)
    (w : CopyRights a (s.regs.get .r15+56#64) (s.regs.get .rsp + 144#64) 12) (tag : WriteWord a (s.regs.get .r15)) :
    DataGrants a validEntry s := by
  have parts : validEntry = pointMove ++ setValid := rfl
  rw [parts,data_grants_append]
  refine ⟨point_move_grants s live b w,?_⟩
  exact good_grants _ (by rw [(point_move s live b).1.entry];exact tag)

structure StoreAccess (a : Authority) (s : Cpu) : Prop where
  key : CopyRights a (s.regs.get .r15+8#64) (s.regs.get .r14) 6
  point : CopyRights a (s.regs.get .r15+56#64) (s.regs.get .rsp + 144#64) 12
  tag : WriteWord a (s.regs.get .r15)

def commitTrace (s : Cpu) :=
  parentTrace copyKey s ++ if s.regs.get .rax = 0#64 then parentTrace validEntry (taggedKey s)
    else parentTrace setInvalid (taggedKey s)

theorem bad_grants (s : Cpu) (write : WriteWord a (s.regs.get .r15)) :
    DataGrants a setInvalid s := by
  rw [setInvalid,data_grants_append]
  exact ⟨tag_grants _ _ write,⟨[],rfl,by simp⟩,trivial⟩

#print axioms tag_grants
#print axioms gate_grants
#print axioms good_grants
#print axioms key_move_grants
#print axioms key_grants
#print axioms point_move_grants
#print axioms point_grants
#print axioms bad_grants

end Crypto.BlsFastAggregateVerifyCached.X86_64.Publish
