import Proofs.BlsG1Mul.X86StandardZeroPrep
import Proofs.BlsG1Add.X86StandardFillMemory

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (loadLimb storeLimb load_limb store_limb copyAddress copyValue)
open Crypto.BlsG1Add.ARM64 (storeWords storeWords_append stores_outside wordRegion)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def copyOneLimb (i : Nat) : List Instr :=
  [loadLimb i,storeLimb .rdx (BitVec.ofNat 64 (8 * i)) (if i = 0 then 3 else 4)]
def copyOne : Nat → List Instr
  | 0 => []
  | n+1 => copyOne n ++ copyOneLimb n

def oneWrites (value : Nat → Val) : Nat → List (Fin 18 × Val)
  | 0 => []
  | n+1 => let i := n % 6; have h : i < 6 := Nat.mod_lt _ (by decide)
    oneWrites value n ++ [(⟨i,by omega⟩,value i)]

theorem copy_one_limb_effect (s : Cpu) (i : Nat) (live : s.ms = none) :
    execute (copyOneLimb i) s =
      {s with
        regs := s.regs.set .rax (s.mem.readSize .q (copyAddress s i))
        mem := s.mem.writeSize .q (s.regs.get .rdx+BitVec.ofNat 64 (8 * i)) (s.mem.readSize .q (copyAddress s i))
        rip := s.rip+BitVec.ofNat 64 (if i = 0 then 3 else 4)+BitVec.ofNat 64 (if i = 0 then 3 else 4)} := by
  simp only [copyOneLimb,execute,List.foldl_cons,List.foldl_nil]
  rw [load_limb _ _ live,store_limb _ .rdx _ _ (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne]

structure CopyFacts (s t : Cpu) (n : Nat) : Prop where
  memory : byteView t.mem = storeWords (s.regs.get .rdx) (byteView s.mem) (oneWrites (copyValue s) n)
  pc : t.rip = s.rip + BitVec.ofNat 64 (8*n-(if n = 0 then 0 else 2))
  stable : ∀ r : GPR, r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem copy_one (s : Cpu) (live : s.ms = none)
    (poolValid : (⟨s.regs.get .rcx,48⟩ : Region).Valid)
    (dstValid : (pointRegion (s.regs.get .rdx)).Valid)
    (apart : (pointRegion (s.regs.get .rdx)).Disjoint ⟨s.regs.get .rcx,48⟩)
    (n : Nat) (bound : n ≤ 6) : CopyFacts s (execute (copyOne n) s) n := by
  induction n with
  | zero => exact ⟨rfl,by simp [copyOne,execute],fun _ _ => rfl,live⟩
  | succ k ih =>
    let t := execute (copyOne k) s
    have old := ih (by omega)
    have effect := copy_one_limb_effect t k old.live
    have pool := old.stable .rcx (by decide)
    have dst := old.stable .rdx (by decide)
    have small : k < 6 := by omega
    have value : t.mem.readSize .q (copyAddress t k) = copyValue s k := by
      rw [byteView_read64,copyAddress,pool,old.memory]
      apply read64_eq_of_cells
      intro j
      apply stores_outside dstValid
      intro hit
      apply apart _ ⟨hit,?_⟩
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ poolValid _ (by change 8*k+j.val < 48; have := j.isLt; omega)
    rw [copyOne,execute_append]
    refine ⟨?_,?_,?_,?_⟩
    · rw [effect,byteView_write64,value,dst,old.memory]
      simp [oneWrites,Nat.mod_eq_of_lt small,storeWords_append,storeWords,wordRegion,pointRegion,
        Crypto.BlsFp12Conjugate.slice]
    · rw [effect,old.pc]
      simp only [BitVec.add_assoc,← BitVec.ofNat_add]
      have width : (8*k-(if k = 0 then 0 else 2))+((if k = 0 then 3 else 4)+(if k = 0 then 3 else 4)) =
          8*(k+1)-(if k+1 = 0 then 0 else 2) := by
        by_cases zero : k = 0 <;> simp [zero,Nat.mul_succ] <;> omega
      rw [Nat.add_assoc,width]
    · intro r different
      rw [effect,Regs.get_set_ne _ _ _ _ (Ne.symm different),old.stable r different]
    · rw [effect]; exact old.live

#print axioms copy_one_limb_effect
#print axioms copy_one
end Crypto.BlsG1Mul.Standard.X86_64
