import Proofs.KzgVerifyCellKzgProofBatch.Counts
import Proofs.KzgBatchImages.ARMLengths

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.CountChecks
open Crypto.Kzg.VerifyCellKzgProofBatch.Counts
open Crypto.Kzg.BatchImages.ARM64.Lengths
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure Frame where
  mem : Arm64.Memory
  stack : Word
  ptr : Field → Word
  count : Word
  status : ExecStatus
  settings : Word
  keys : Word
  work : Word
  result : Word

def frame (s : State) : Frame :=
  ⟨s.mem,s.sp,fun k => s.readReg64 (site k.key).ptr,s.readReg64 .x26,s.status,
    s.readReg64 .x19,s.readReg64 .x20,s.readReg64 .x24,s.readReg64 .x25⟩

def checks : Program State (InstructionObservation) Frame where
  pc := State.pc
  frame := frame
  enter k := BitVec.ofNat 64 (site k.key).offset
  accept := 124
  reject := 1880
  cost := 3
  step k s := runDecoded (ops k.key) s
  events k s := decodedEvents (ops k.key) s

structure Valid (v : Input) (stack : Word) (ptr : Field → Word) (f : Frame) : Prop where
  sp : f.stack = stack
  pointers : f.ptr = ptr
  count : f.count.toNat = v.commitments.size
  sizes : ∀ k, (f.mem.read64 (f.ptr k + 16)).toNat = Field.size v k
  read : ∀ k, f.mem.canRead (f.ptr k + 16) 8 = true

private theorem test {v stack ptr} {s : State} (h : Valid v stack ptr (frame s)) (k : Field) :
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
    change (runDecoded (ops k.key) s).pc = _ ∧ frame (runDecoded (ops k.key) s) = frame s ∧ _
    rw [effect s k.key (h.read k)]
    refine ⟨?_,?_,?_⟩
    · simp only [pc,test h k,BitVec.add_assoc]
      cases k <;> split <;> rfl
    · unfold frame
      congr 1
      funext j
      cases j <;> rfl
    · rfl
  · intro k s t hs ht pc
    have ptrEq : s.readReg64 (site k.key).ptr = t.readReg64 (site k.key).ptr :=
      congrFun (hs.pointers.trans ht.pointers.symm) k
    exact same_trace s t k.key (hs.read k) (ht.read k) pc (hs.sp.trans ht.sp.symm) ptrEq
      ((test hs k).trans (test ht k).symm)

#print axioms rule
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.CountChecks
