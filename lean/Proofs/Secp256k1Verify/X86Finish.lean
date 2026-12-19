import Proofs.Secp256k1Verify.Answer
import Proofs.Secp256k1Verify.X86ReturnReplay

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.X86_64 (savedReg)
open Sign (bit64)

structure Completed (value : Option Bool) (s u t : Cpu) : Prop where
  status : t.regs.get .rax = Verify.status value
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  memory : (byteView t.mem) = answer (byteView u.mem) (s.regs.get .rcx) value
  live : t.ms = none

def finish : Option Bool → List Instr
  | none => restoreCode
  | some _ => publish ++ restoreCode

def Ready (base : BitVec 64) (a : Authority) (s u : Cpu) : Option Bool → Prop
  | none => ReturnFrame base a s u ∧ u.rip = base + 1115#64 ∧ u.regs.get .rax = 5
  | some b => StoreReady base a s u ∧ u.regs.get .rbp = bit64 b

variable {base a s u value}

attribute [local irreducible] runOps parentTrace

theorem Ready.run (h : Ready base a s u value) :
    LinkedReplay (family base) a u (parentTrace (finish value) u) (runOps (finish value) u) ∧
    Completed value s u (runOps (finish value) u) := by
  cases value with
  | none =>
    obtain ⟨f,atEnd,invalid⟩ := h
    have z := f.restored
    exact ⟨f.replay atEnd, z.status.trans invalid,z.pc,z.stack,z.saved,congrArg byteView z.memory,z.live⟩
  | some b =>
    obtain ⟨f,flag⟩ := h
    have w := f.done
    have z := f.after.restored
    have q : (runOps publish u).rip = base + 1115#64 := by rw [w.pc,f.pc,BitVec.add_assoc]; rfl
    rw [finish,trace_append,execute_append]
    refine ⟨f.replay.append (f.after.replay q),z.status.trans w.status,z.pc,z.stack,z.saved,?_,z.live⟩
    rw [z.memory,w.memory,f.out,flag]
    rfl

theorem ReturnFrame.public {other} {t v} (f : ReturnFrame base a s u)
    (g : ReturnFrame base other t v) (pc : u.rip = v.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace restoreCode u = parentTrace restoreCode v := by
  exact restore_public pc (by rw [f.stack,g.stack,sp]) f.live g.live

theorem Ready.public {other} {t v} (h : Ready base a s u value)
    (g : Ready base other t v value) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (out : s.regs.get .rcx = t.regs.get .rcx) :
    parentTrace (finish value) u = parentTrace (finish value) v := by
  cases value with
  | none =>
    obtain ⟨p,c,_⟩ := h
    obtain ⟨q,d,_⟩ := g
    exact p.public q (c.trans d.symm) sp
  | some b =>
    obtain ⟨p,_⟩ := h
    obtain ⟨q,_⟩ := g
    have front := publish_public (p.pc.trans q.pc.symm) (by rw [p.out,q.out,out]) p.live q.live
    have back := p.after.public q.after (by rw [p.done.pc,q.done.pc,p.pc,q.pc]) sp
    rw [finish,trace_append,trace_append,front,back]

theorem finish_cost (v : Option Bool) (s : Cpu) : (parentTrace (finish v) s).length ≤ 17 := by
  rw [ECDH.X86_64.parent_trace_length]
  cases v <;> simp only [finish] <;> decide +kernel

end Crypto.Secp256k1.Verify.X86_64
