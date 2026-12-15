import Proofs.BlsKeyCacheFill.X86StorePath

namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : Cpu} {r : Request} {i : Nat}


open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (move_effect lea_word_effect localAccesses)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append parent_trace_length)
set_option maxHeartbeats 3600000

theorem tag_public (v : Val) (pc : s.rip = t.rip) (entry : s.regs.get .r15 = t.regs.get .r15) :
    parentTrace (storeStatus v) s = parentTrace (storeStatus v) t := by
  simp [storeStatus,parentTrace,observes_eq,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,pc,entry]

theorem set_public (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (entry : s.regs.get .r15 = t.regs.get .r15) :
    parentTrace setValid s = parentTrace setValid t := by
  rw [setValid,parent_trace_append,parent_trace_append,tag_public _ pc entry,tag_effect s _ ls,tag_effect t _ lt]
  simp only [parentTrace,pc]
  rfl

theorem gate_public (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace gate s = parentTrace gate t := by
  simp only [gate,parentTrace,key_test s ls,key_test t lt,keyTested,pc]
  rfl

theorem key_public (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (entry : s.regs.get .r15 = t.regs.get .r15)
    (read : s.regs.get .r14 = t.regs.get .r14)
    (buf : Buffers (s.regs.get .r15+8#64) (s.regs.get .r14) 6) :
    parentTrace copyKey s = parentTrace copyKey t := by
  have b : Buffers (t.regs.get .r15+8#64) (t.regs.get .r14) 6 := by rw [←entry,←read];exact buf
  have parts : copyKey = keyMove ++ gate := store_bytes.1
  obtain ⟨a,_,p,_⟩ := key_move s ls buf
  obtain ⟨d,_,q,_⟩ := key_move t lt b
  obtain ⟨h,_,hp,hs,ht,_⟩ := key_head s ls
  obtain ⟨z,_,zp,zs,zt,_⟩ := key_head t lt
  have heads : parentTrace keyHead s = parentTrace keyHead t := by
    simp only [keyHead,parentTrace,move_effect _ _ _ ls,move_effect _ _ _ lt,lea_word_effect,ls,lt,pc]
    rfl
  have copiesEq := copies_public (execute keyHead s) (execute keyHead t)
    (h.live.trans ls) (z.live.trans lt) (by rw [hp,zp,pc]) (by rw [hs,zs,read]) (by rw [ht,zt,entry])
    (size := 6) (by rw [ht,hs];exact buf) 6 le_rfl
  have moves : parentTrace keyMove s = parentTrace keyMove t := by
    rw [keyMove,parent_trace_append,parent_trace_append,heads]
    exact congrArg _ copiesEq
  rw [parts,parent_trace_append,parent_trace_append,moves]
  exact congrArg _ (gate_public (a.live.trans ls) (d.live.trans lt)
    (by rw [p,q,pc]))

theorem point_public (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (entry : s.regs.get .r15 = t.regs.get .r15)
    (read : s.regs.get .rsp = t.regs.get .rsp)
    (buf : Buffers (s.regs.get .r15+56#64) (s.regs.get .rsp) 12) :
    parentTrace validEntry s = parentTrace validEntry t := by
  have b : Buffers (t.regs.get .r15+56#64) (t.regs.get .rsp) 12 := by rw [←entry,←read];exact buf
  have parts : validEntry = pointMove ++ setValid := store_bytes.2.1
  obtain ⟨a,_,p,_⟩ := point_move s ls buf
  obtain ⟨d,_,q,_⟩ := point_move t lt b
  obtain ⟨h,_,hp,hs,ht,_⟩ := point_head s ls
  obtain ⟨z,_,zp,zs,zt,_⟩ := point_head t lt
  have heads : parentTrace pointHead s = parentTrace pointHead t := by
    simp only [pointHead,parentTrace,lea_word_effect,ls,lt,pc]
    rfl
  have copiesEq := copies_public (execute pointHead s) (execute pointHead t)
    (h.live.trans ls) (z.live.trans lt) (by rw [hp,zp,pc]) (by rw [hs,zs,read]) (by rw [ht,zt,entry])
    (size := 12) (by rw [ht,hs];exact buf) 12 le_rfl
  have moves : parentTrace pointMove s = parentTrace pointMove t := by
    rw [pointMove,parent_trace_append,parent_trace_append,heads]
    exact congrArg _ copiesEq
  rw [parts,parent_trace_append,parent_trace_append,moves]
  exact congrArg _ (set_public (a.live.trans ls) (d.live.trans lt)
    (by rw [p,q,pc]) (by rw [a.entry,d.entry,entry]))

theorem store_public (ls : s.ms = none) (lt : t.ms = none)
    (badS : canonical (s.rip+288#64) = true) (badT : canonical (t.rip+288#64) = true)
    (pc : s.rip = t.rip) (entry : s.regs.get .r15 = t.regs.get .r15)
    (read : s.regs.get .r14 = t.regs.get .r14) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (status : s.regs.get .rax = t.regs.get .rax)
    (buf : Buffers (s.regs.get .r15+8#64) (s.regs.get .r14) 6)
    (point : Buffers (s.regs.get .r15+56#64) (s.regs.get .rsp) 12) :
    commitTrace s = commitTrace t := by
  obtain ⟨h,_,p⟩ := key_step s ls badS buf
  obtain ⟨z,_,q⟩ := key_step t lt badT (by rw [←entry,←read];exact buf)
  have pcEq : (taggedKey s).rip = (taggedKey t).rip := by rw [p,q,pc,status]
  have dstEq := h.entry.trans (entry.trans z.entry.symm)
  rw [commitTrace,commitTrace,key_public ls lt pc entry read buf,status]
  split
  · rw [point_public (h.live.trans ls) (z.live.trans lt) pcEq dstEq
      (h.stack.trans (sp.trans z.stack.symm)) (by rw [h.entry,h.stack];exact point)]
  · rw [store_bytes.2.2.1,tag_public _ pcEq dstEq]

theorem store_bound (s : Cpu) : (commitTrace s).length ≤ 82 := by
  unfold commitTrace
  split <;> simp only [List.length_append,parent_trace_length] <;> decide +kernel

end Crypto.BlsKeyCacheFill.X86_64
