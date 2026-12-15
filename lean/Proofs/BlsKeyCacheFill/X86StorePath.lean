import Proofs.BlsKeyCacheFill.X86CopyRights

namespace Crypto.BlsKeyCacheFill.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (DataGrants localAccesses CodeAuthority data_grants_append execute_append)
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
  have parts : copyKey = keyMove ++ gate := store_bytes.1
  rw [parts,data_grants_append]
  refine ⟨key_move_grants s live b w,?_⟩
  exact gate_grants _ _

theorem point_move_grants (s : Cpu) (live : s.ms = none)
    (b : Buffers (s.regs.get .r15+56#64) (s.regs.get .rsp) 12)
    (w : CopyRights a (s.regs.get .r15+56#64) (s.regs.get .rsp) 12) :
    DataGrants a pointMove s := by
  rw [pointMove,data_grants_append]
  obtain ⟨h,_,_,source,target,_⟩ := point_head s live
  exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,
    copies_grants (execute pointHead s) a (h.live.trans live) (size := 12)
      (by rw [source,target];exact b) (by rw [source,target];exact w) 12 le_rfl⟩

theorem point_grants (s : Cpu) (live : s.ms = none)
    (b : Buffers (s.regs.get .r15+56#64) (s.regs.get .rsp) 12)
    (w : CopyRights a (s.regs.get .r15+56#64) (s.regs.get .rsp) 12) (tag : WriteWord a (s.regs.get .r15)) :
    DataGrants a validEntry s := by
  have parts : validEntry = pointMove ++ setValid := store_bytes.2.1
  rw [parts,data_grants_append]
  refine ⟨point_move_grants s live b w,?_⟩
  exact good_grants _ (by rw [(point_move s live b).1.entry];exact tag)

structure StoreAccess (a : Authority) (s : Cpu) : Prop where
  key : CopyRights a (s.regs.get .r15+8#64) (s.regs.get .r14) 6
  point : CopyRights a (s.regs.get .r15+56#64) (s.regs.get .rsp) 12
  tag : WriteWord a (s.regs.get .r15)

def commitTrace (s : Cpu) :=
  parentTrace copyKey s ++ if s.regs.get .rax = 0#64 then parentTrace validEntry (taggedKey s)
    else parentTrace invalidEntry (taggedKey s)

theorem commit_path (s : Cpu) (code : loaded instructions base s)
    (rights : CodeAuthority instructions base a) (site : s.rip = base+177#64)
    (live : s.ms = none) (bad : canonical (base+465#64) = true) (done : canonical (base+472#64) = true)
    (access : StoreAccess a s) (key : Buffers (s.regs.get .r15+8#64) (s.regs.get .r14) 6)
    (point : Buffers (s.regs.get .r15+56#64) (s.regs.get .rsp) 12) :
    LinkedReplay (mainFamily base) a s (commitTrace s) (commit s) := by
  obtain ⟨h,_,p⟩ := key_step s live (by rw [site,BitVec.add_assoc];exact bad) key
  have ok := h.live.trans live
  have path : LinkedReplay (mainFamily base) a s (parentTrace copyKey s) (taggedKey s) :=
    fragment_replay fragments.2.2.2.2.2.2.2.2.1 site code rights (key_grants s live key access.key) ok
  have tag : WriteWord a ((taggedKey s).regs.get .r15) := by rw [h.entry];exact access.tag
  have nextCode : loaded instructions base (taggedKey s) := by
    exact path.keeps_code ⟨rights.code,rights.separate⟩ code
  by_cases valid : s.regs.get .rax = 0#64
  · rw [commitTrace,commit,if_pos valid,if_pos valid]
    rw [if_pos valid,site,BitVec.add_assoc] at p
    have b : Buffers ((taggedKey s).regs.get .r15+56#64) ((taggedKey s).regs.get .rsp) 12 := by
      rw [h.entry,h.stack];exact point
    have last := (point_step (taggedKey s) ok (by rw [p,BitVec.add_assoc];exact done) b).1
    exact path.append (fragment_replay fragments.2.2.2.2.2.2.2.2.2.1 p nextCode rights
      (point_grants _ ok b (by rw [h.entry,h.stack];exact access.point) tag) (last.live.trans ok))
  · rw [commitTrace,commit,if_neg valid,if_neg valid]
    rw [if_neg valid,site,BitVec.add_assoc] at p
    have last := (bad_tag (taggedKey s) ok).1
    exact path.append (fragment_replay fragments.2.2.2.2.2.2.2.2.2.2.1 p nextCode rights
      (by rw [store_bytes.2.2.1];exact tag_grants _ _ tag) (last.live.trans ok))

end Crypto.BlsKeyCacheFill.X86_64
