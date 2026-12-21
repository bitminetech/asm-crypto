import Proofs.KzgRecoverCellsAndKzgProofs.X86Stable
import Proofs.KzgRecoverCellsAndKzgProofs.X86Payload

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchImages.X86_64
open BatchImages.IndexCheck (data)
open Crypto.X86_64 (byteView byteView_read64)
structure Prepared (l : Layout) (v : Input) (s t : Cpu) : Prop where
  accepted : (BatchImages.IndexCheck.Request.recover v).Accepted
  pc : t.rip = s.rip + 126#64
  mem : t.mem = spilled s
  sp : t.regs.get .rsp = (stack s).body
  live : t.ms = none
  settings : t.regs.get .rbx = l.settings
  indices : t.regs.get .rbp = data l.indices (.recover v)
  cells : t.regs.get .r12 = (l.cells.payload 2048 v.cells.size).base
  work : t.regs.get .r13 = l.work + 8
  result : t.regs.get .r14 = l.result
  proofs : t.regs.get .r15 = l.proofs
  arg : t.regs.get .rdi = data l.indices (.recover v)
  length : t.regs.get .rsi = (stack s).body

def beforeCall (s : Cpu) := execute (code .pointers) (screened s)

attribute [local irreducible] screened

theorem Dispatch.prepare {l v s} {c : Context} (h : Dispatch c l v s) :
    Prepared l v s (beforeCall s) := by
  have pos := h.screen.2
  rw [h.proceed,← h.loaded.pc] at pos
  obtain ⟨eq,ok,mem⟩ := h.args
  unfold beforeCall
  generalize screened s = u at *
  unfold bank workArgs initial at eq
  rw [Registers.mk.injEq] at eq
  obtain ⟨sp,key,idx,cell,w,out,proof⟩ := eq
  obtain ⟨pos',m,b,live,_,k,i,j,w',o,p,arg,last⟩ := pointers u ok
  rw [pos,BitVec.add_assoc] at pos'
  rw [idx,mem,byteView_read64] at i
  rw [cell,mem,byteView_read64] at j
  obtain ⟨a,d⟩ := (h.entry.space.transport h.entry.data (savedCount h.entry.space.room)).data.pointers
  refine ⟨⟨h.enough,h.proceed⟩,pos',m.trans mem,b.trans sp,live,
    k.trans key,i.trans a,j.trans d,w'.trans w,o.trans out,p.trans proof,
    arg.trans (i.trans a),?_⟩
  exact last.trans sp

#print axioms Dispatch.prepare
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
