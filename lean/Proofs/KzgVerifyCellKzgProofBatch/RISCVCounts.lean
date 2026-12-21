import Proofs.KzgVerifyCellKzgProofBatch.Counts
import Proofs.KzgBatchImages.RISCVLengths

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.CountChecks
open Crypto.Kzg.VerifyCellKzgProofBatch.Counts
open Crypto.Kzg.BatchImages.RISCV64.Lengths
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (execute observations)

structure Frame where
  mem : Arm64.Memory
  stack : Word
  ptr : Field → Word
  count : Word
  settings : Word
  keys : Word
  work : Word
  result : Word

def frame (s : CPU) : Frame :=
  ⟨s.mem,s.reg 2,fun k => s.reg (site k.key).ptr,s.reg 24,
    s.reg 9,s.reg 18,s.reg 22,s.reg 23⟩

def checks : Program CPU (List Access) Frame where
  pc := CPU.pc
  frame := frame
  enter k := BitVec.ofNat 64 (site k.key).offset
  accept := 88
  reject := 1370
  cost := 2
  step k s := execute (ops k.key) s
  events k s := observations (ops k.key) s

structure Valid (v : Input) (stack : Word) (ptr : Field → Word) (f : Frame) : Prop where
  sp : f.stack = stack
  pointers : f.ptr = ptr
  count : f.count.toNat = v.commitments.size
  sizes : ∀ k, (f.mem.read64 (f.ptr k + 16)).toNat = Field.size v k

private theorem test {v stack ptr} {s : CPU} (h : Valid v stack ptr (frame s)) (k : Field) :
    value s k.key = n s k.key ↔ Field.size v k = v.commitments.size := by
  have expected : (n s k.key).toNat = v.commitments.size := by cases k <;> exact h.count
  have actual : (value s k.key).toNat = Field.size v k := h.sizes k
  rw [← BitVec.toNat_inj,actual,expected]

theorem rule (v : Input) (base stack : Word) (ptr : Field → Word) :
    Rule checks base v (Valid v stack ptr) := by
  refine ⟨by decide,?_,?_⟩
  · intro k s h pc
    change Valid v stack ptr (frame s) at h
    change s.pc = base + BitVec.ofNat 64 (site k.key).offset at pc
    change (execute (ops k.key) s).pc = _ ∧ frame (execute (ops k.key) s) = frame s ∧ _
    rw [effect s k.key]
    refine ⟨?_,?_,?_⟩
    · simp only [pc,test h k,BitVec.add_assoc]
      cases k <;> split <;> rfl
    · unfold frame
      simp (config := {decide := true}) [CPU.reg,CPU.put,Vector.getElem_set]
      funext j
      cases j <;> simp (config := {decide := true}) [Field.key,site]
    · rfl
  · intro k s t hs ht pc
    have ptrEq : s.reg (site k.key).ptr = t.reg (site k.key).ptr :=
      congrFun (hs.pointers.trans ht.pointers.symm) k
    exact same_trace s t k.key pc ptrEq

#print axioms rule
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.CountChecks
