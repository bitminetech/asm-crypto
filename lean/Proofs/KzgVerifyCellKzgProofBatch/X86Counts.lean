import Proofs.KzgVerifyCellKzgProofBatch.Counts
import Proofs.KzgBatchImages.X86Lengths

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.CountChecks
open Crypto.Kzg.VerifyCellKzgProofBatch.Counts
open Crypto.Kzg.BatchImages.X86_64.Lengths
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

structure Frame where
  mem : Mem
  stack : Word
  ptr : Field → Word
  count : Word
  live : Option MsErr
  direction : Bool
  settings : Word
  keys : Word
  work : Word

def frame (s : Cpu) : Frame :=
  ⟨s.mem,s.regs.get .rsp,fun k => s.regs.get (site k.key).ptr,s.regs.get .rax,s.ms,s.flags.df,
    s.regs.get .rbx,s.regs.get .rbp,s.regs.get .r15⟩

def checks : Program Cpu (Crypto.X86_64.Event) Frame where
  pc := Cpu.rip
  frame := frame
  enter k := BitVec.ofNat 64 (site k.key).offset
  accept := 102
  reject := 2352
  cost := 2
  step k s := execute (ops k.key) s
  events k s := rangeEvents (ops k.key) s

structure Valid (v : Input) (stack : Word) (ptr : Field → Word) (f : Frame) : Prop where
  sp : f.stack = stack
  pointers : f.ptr = ptr
  count : f.count.toNat = v.commitments.size
  sizes : ∀ k, (f.mem.readSize .q (f.ptr k + 16)).toNat = Field.size v k
  live : f.live = none

private theorem test {v stack ptr} {s : Cpu} (h : Valid v stack ptr (frame s)) (k : Field) :
    value s k.key = n s k.key ↔ Field.size v k = v.commitments.size := by
  have expected : (n s k.key).toNat = v.commitments.size := by cases k <;> exact h.count
  have actual : (value s k.key).toNat = Field.size v k := h.sizes k
  rw [← BitVec.toNat_inj,actual,expected]

theorem rule (v : Input) (base stack : Word) (ptr : Field → Word)
    (target : canonical (base + 2352#64) = true) :
    Rule checks base v (Valid v stack ptr) := by
  refine ⟨by decide,?_,?_⟩
  · intro k s h pc
    change Valid v stack ptr (frame s) at h
    change s.rip = base + BitVec.ofNat 64 (site k.key).offset at pc
    have jump : canonical (s.rip + bad k.key) = true := by
      rw [pc,BitVec.add_assoc]
      cases k <;> exact target
    change (execute (ops k.key) s).rip = _ ∧ frame (execute (ops k.key) s) = frame s ∧ _
    rw [effect s k.key h.live jump]
    refine ⟨?_,?_,?_⟩
    · simp only [pc,test h k,BitVec.add_assoc]
      cases k <;> split <;> rfl
    · rfl
    · rfl
  · intro k s t hs ht pc
    have ptrEq : s.regs.get (site k.key).ptr = t.regs.get (site k.key).ptr :=
      congrFun (hs.pointers.trans ht.pointers.symm) k
    exact same_trace s t k.key hs.live ht.live pc ptrEq

#print axioms rule
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.CountChecks
