import Proofs.BlsG1AddAffine.X86ADXEmitGeneric
import Proofs.BlsG1Add.X86StandardFillMemory

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4300000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 DataByte)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.BlsG1Add.Standard.X86_64 (loadLimb storeLimb load_limb store_limb load_limb_access store_limb_access copyAddress)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def transferLimb (i : Nat) : List Instr :=
  [loadLimb i,storeLimb .rdx (BitVec.ofNat 64 (8*i)) (if i = 0 then 3 else 4)]

def transfer : Nat → List Instr
  | 0 => []
  | n+1 => transfer n ++ transferLimb n

private theorem transfer_step (s : Cpu) (i : Nat) (live : s.ms = none) :
    execute (transferLimb i) s =
      {s with
        regs := s.regs.set .rax (s.mem.readSize .q (copyAddress s i))
        mem := s.mem.writeSize .q (s.regs.get .rdx+BitVec.ofNat 64 (8*i))
          (s.mem.readSize .q (copyAddress s i))
        rip := s.rip+BitVec.ofNat 64 (if i = 0 then 3 else 4)+BitVec.ofNat 64 (if i = 0 then 3 else 4)} := by
  simp only [transferLimb,execute,List.foldl_cons,List.foldl_nil]
  rw [load_limb _ _ live, store_limb _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne]

private theorem permit_word (a : Authority) (write : Bool) (p : Val)
    (rights : ∀ j < 8, canonical (p+BitVec.ofNat 64 j) = true ∧
      (if write then a.writable (p+BitVec.ofNat 64 j) else a.readable (p+BitVec.ofNat 64 j))) :
    ∀ access ∈ ([⟨write,p,8⟩] : List DataAccess), ∀ q, DataByte access q →
      canonical q = true ∧ (if access.write then a.writable q else a.readable q) := by
  intro access member q hit
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨j,width,rfl⟩ := hit
  exact rights _ width

structure Transferred (s out : Cpu) (n : Nat) : Prop where
  value : byteView out.mem = copyWords (byteView s.mem) (s.regs.get .rdx) (s.regs.get .rcx) n
  pc : out.rip = s.rip+BitVec.ofNat 64 (8*n-(if n = 0 then 0 else 2))
  saved : ∀ r : GPR, r ≠ .rax → out.regs.get r = s.regs.get r
  live : out.ms = none

theorem transfer_field (a : Authority) (s : Cpu)
    (live : s.ms = none)
    (src : (copiedRegion (s.regs.get .rcx) 6).Valid) (dst : (copiedRegion (s.regs.get .rdx) 6).Valid)
    (disjoint : (copiedRegion (s.regs.get .rdx) 6).Disjoint (copiedRegion (s.regs.get .rcx) 6))
    (read : CanRead (copiedRegion (s.regs.get .rcx) 6) a)
    (write : CanWrite (copiedRegion (s.regs.get .rdx) 6) a)
    (n : Nat) (bound : n ≤ 6) :
    Transferred s (execute (transfer n) s) n ∧ DataGrants a (transfer n) s := by
  induction n with
  | zero => exact ⟨⟨rfl,by simp [transfer,execute],fun _ _ => rfl,live⟩,trivial⟩
  | succ n ih =>
    let mid := execute (transfer n) s
    obtain ⟨old, grants⟩ := ih (by omega)
    have l := old.saved .rcx (by decide)
    have r := old.saved .rdx (by decide)
    have next := transfer_step mid n old.live
    rw [transfer,execute_append,data_grants_append]
    change Transferred s (execute (transferLimb n) mid) (n+1) ∧ _
    refine ⟨⟨?_,?_,?_,?_⟩,grants,?_⟩
    · rw [next,byteView_write64,byteView_read64,copyAddress,l,r,old.value]
      rw [source_word _ _ _ _ _ _ dst src (.inr disjoint) (Nat.le_refl _) (by omega)]
      rfl
    · rw [next, old.pc]
      simp only [BitVec.add_assoc,← BitVec.ofNat_add]
      congr 2
      by_cases empty : n = 0 <;> simp [empty,Nat.mul_succ] <;> omega
    · intro reg different
      rw [next,Regs.get_set_ne _ _ _ _ (Ne.symm different),old.saved reg different]
    · rw [next]
      exact old.live
    · refine ⟨⟨_,load_limb_access mid n,permit_word a false _ ?_⟩,?_⟩
      · intro j width
        rw [copyAddress,l,BitVec.add_assoc,← BitVec.ofNat_add]
        exact read _ (caller_region_contains_offset _ src _ (by change 8*n+j < 48; omega))
      · rw [load_limb _ _ old.live]
        refine ⟨⟨_,store_limb_access _ _ _ _,permit_word a true _ ?_⟩,trivial⟩
        intro j width
        rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdx),r,BitVec.add_assoc,← BitVec.ofNat_add]
        exact write _ (caller_region_contains_offset _ dst _ (by change 8*n+j < 48; omega))

end Crypto.BlsG1AddAffine.X86_64.ADX
