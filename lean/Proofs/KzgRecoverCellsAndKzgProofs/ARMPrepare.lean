import Proofs.KzgRecoverCellsAndKzgProofs.ARMStable
import Proofs.KzgRecoverCellsAndKzgProofs.ARMPayload

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.ARM64
open BatchImages.IndexCheck (data count)
open Crypto.HMACSHA256.ARM64 (frameMem)
structure Prepared (l : Layout) (v : Input) (s t : State) : Prop where
  accepted : (BatchImages.IndexCheck.Request.recover v).Accepted
  pc : t.pc = s.pc + 132#64
  mem : t.mem = frameMem s 96
  sp : t.sp = (stack s).body
  live : t.status = .Running
  settings : t.readReg64 .x19 = l.settings
  indices : t.readReg64 .x20 = data l.indices (.recover v)
  cells : t.readReg64 .x21 = (l.cells.payload 2048 v.cells.size).base
  work : t.readReg64 .x22 = l.work + 8
  result : t.readReg64 .x23 = l.result
  proofs : t.readReg64 .x24 = l.proofs
  n : (t.readReg64 .x25).toNat = v.indices.length
  arg : t.readReg64 .x0 = data l.indices (.recover v)
  length : t.readReg64 .x1 = (count l.indices).base

def beforeCall (s : State) := runDecoded (code .pointers) (screened s)

attribute [local irreducible] screened

theorem Dispatch.prepare {l v s} {c : Context} (h : Dispatch c l v s) :
    Prepared l v s (beforeCall s) := by
  have pos := h.screen.2
  rw [h.proceed,← h.loaded.pc] at pos
  obtain ⟨eq,len,mem,ok⟩ := h.args
  unfold beforeCall
  generalize screened s = u at *
  unfold bank workArgs initial at eq
  rw [Registers.mk.injEq] at eq
  obtain ⟨sp,key,idx,cell,w,out,proof⟩ := eq
  have ra : u.mem.canRead (u.readReg64 .x20 + 8#64) 8 = true := by
    rw [mem,idx]
    exact BatchImages.header_read h.entry.space.valid.indices (h.entry.read .indices) 8 (by decide)
  have rb : u.mem.canRead (u.readReg64 .x21 + 8#64) 8 = true := by
    rw [mem,cell]
    exact BatchImages.header_read h.entry.space.valid.cells (h.entry.read .cells) 8 (by decide)
  obtain ⟨pos',m,b,live,k,i,j,w',o,p,n,_,arg,last⟩ := pointers u ra rb
  rw [pos,BitVec.add_assoc] at pos'
  rw [idx,mem] at i
  rw [cell,mem] at j
  obtain ⟨a,d⟩ := h.entry.contents.data.pointers
  refine ⟨⟨h.enough,h.proceed⟩,pos',m.trans mem,b.trans sp,live.trans ok,
    k.trans key,i.trans a,j.trans d,w'.trans w,o.trans out,p.trans proof,
    (congrArg BitVec.toNat n).trans len,arg.trans (i.trans a),?_⟩
  rw [last,idx]; rfl

#print axioms Dispatch.prepare
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
