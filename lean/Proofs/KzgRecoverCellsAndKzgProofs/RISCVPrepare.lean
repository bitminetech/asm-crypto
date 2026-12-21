import Proofs.KzgRecoverCellsAndKzgProofs.RISCVStable
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPayload

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.BatchImages.RISCV64
open BatchImages.IndexCheck (data count)

structure Prepared (l : Layout) (v : Input) (s t : CPU) : Prop where
  accepted : (BatchImages.IndexCheck.Request.recover v).Accepted
  pc : t.pc = s.pc + 106#64
  mem : t.mem = stackMemory s
  sp : t.reg 2 = (stack s).body
  settings : t.reg 9 = l.settings
  indices : t.reg 18 = data l.indices (.recover v)
  cells : t.reg 19 = (l.cells.payload 2048 v.cells.size).base
  work : t.reg 20 = l.work + 8
  result : t.reg 21 = l.result
  proofs : t.reg 22 = l.proofs
  n : (t.reg 23).toNat = v.indices.length
  arg : t.reg 10 = data l.indices (.recover v)
  length : t.reg 11 = (count l.indices).base

def beforeCall (s : CPU) := execute (code .pointers) (screened s)

attribute [local irreducible] screened

theorem Dispatch.prepare {l v s} {c : Context} (h : Dispatch c l v s) :
    Prepared l v s (beforeCall s) := by
  have pos := h.screen.2
  rw [h.proceed,← h.loaded.pc] at pos
  obtain ⟨eq,len,mem⟩ := h.args
  unfold beforeCall
  generalize screened s = u at *
  unfold bank workArgs initial at eq
  rw [Registers.mk.injEq] at eq
  obtain ⟨sp,key,idx,cell,w,out,proof⟩ := eq
  obtain ⟨pos',m,b,k,i,j,w',o,p,n,_,arg,last⟩ := pointers u
  rw [pos,BitVec.add_assoc] at pos'
  rw [idx,mem] at i
  rw [cell,mem] at j
  obtain ⟨a,d⟩ := h.entry.contents.data.pointers
  refine ⟨⟨h.enough,h.proceed⟩,pos',m.trans mem,b.trans sp,
    k.trans key,i.trans a,j.trans d,w'.trans w,o.trans out,p.trans proof,
    (congrArg BitVec.toNat n).trans len,arg.trans (i.trans a),?_⟩
  rw [last,idx]; rfl

#print axioms Dispatch.prepare
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
