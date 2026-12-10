import Proofs.BlsG1Add.X86ADXFill
import Proofs.BlsG1Add.ARMInfinityMemory

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5800000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (DataGrants dataAccesses data_grants_append)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 DataByte)
open Crypto.BlsG1Add.ARM64 (storeWords storeWords_append stores_outside read_stores wordRegion infinityWord)
open Crypto.BlsG1Double (pointRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset DataAccess)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def xyWrites (value : Nat → Val) : Nat → List (Fin 18 × Val)
  | 0 => []
  | n+1 =>
    let i := n % 6
    have h : i < 6 := Nat.mod_lt _ (by decide)
    xyWrites value n ++ [(⟨i,by omega⟩,value i),(⟨i+6,by omega⟩,value i)]

def zWrites : Nat → List (Fin 18 × Val)
  | 0 => []
  | n+1 =>
    let i := n % 6
    have h : i < 6 := Nat.mod_lt _ (by decide)
    zWrites n ++ [(⟨i+12,by omega⟩,0#64)]

def copyValue (s : Cpu) (i : Nat) := (byteView s.mem).read64 (copyAddress s i)

structure FillRights (a : Authority) (pool dst : Val) : Prop where
  poolValid : (⟨pool,48⟩ : Region).Valid
  outputValid : (pointRegion dst).Valid
  disjoint : (pointRegion dst).Disjoint ⟨pool,48⟩
  read : ∀ i : Fin 6, ReadWord a (pool+BitVec.ofNat 64 (8*i.val))
  write : ∀ i : Fin 18, WriteWord a (dst+BitVec.ofNat 64 (8*i.val))

private theorem copy_value_unchanged (s : Cpu) {a : Authority}
    (rights : FillRights a (s.regs.get .rcx) (s.regs.get .r13)) (writes : List (Fin 18 × Val)) (i : Fin 6) :
    (storeWords (s.regs.get .r13) (byteView s.mem) writes).read64 (copyAddress s i.val) = copyValue s i.val := by
  apply read64_eq_of_cells
  intro j
  apply stores_outside rights.outputValid
  intro hit
  apply rights.disjoint _ ⟨hit,?_⟩
  rw [copyAddress,BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ rights.poolValid _ (by change 8*i.val+j.val < 48; have := i.isLt; have := j.isLt; omega)

theorem load_limb_access (s : Cpu) (i : Nat) :
    dataAccesses s (loadLimb i) = some [⟨false,copyAddress s i,8⟩] := by
  simp [dataAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadLimb,copyAddress,
    Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]

theorem store_limb_access (s : Cpu) (dst : GPR) (off : Val) (len : Nat) :
    dataAccesses s (storeLimb dst off len) = some [⟨true,s.regs.get dst+off,8⟩] := by
  simp [dataAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,storeLimb,
    Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]

private theorem word_grant (a : Authority) (write : Bool) (p : Val)
    (rights : ∀ j < 8, canonical (p+BitVec.ofNat 64 j) = true ∧
      (if write then a.writable (p+BitVec.ofNat 64 j) else a.readable (p+BitVec.ofNat 64 j))) :
    ∀ x ∈ ([⟨write,p,8⟩] : List DataAccess), ∀ y, DataByte x y →
      canonical y = true ∧ (if x.write then a.writable y else a.readable y) := by
  intro _ found _ hit
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j, width, rfl⟩ := hit
  exact rights _ width

private theorem copy_grants (s : Cpu) (a : Authority) (i : Nat) (live : s.ms = none)
    (read : ReadWord a (copyAddress s i))
    (left : WriteWord a (s.regs.get .r13+BitVec.ofNat 64 (8*i)))
    (right : WriteWord a (s.regs.get .r13+BitVec.ofNat 64 (48+8*i))) :
    DataGrants a (copyLimb i) s := by
  refine ⟨⟨_,load_limb_access s i,word_grant _ false _ read⟩,⟨_,store_limb_access _ _ _ _,word_grant _ true _ ?_⟩,
    ⟨_,store_limb_access _ _ _ _,word_grant _ true _ ?_⟩,trivial⟩
  · rw [load_limb _ _ live]
    simpa [Regs.get_set_ne] using left
  · simp (disch := first | assumption | rfl) only [load_limb,store_limb]
    simpa [Regs.get_set_ne] using right

structure XYFacts (s t : Cpu) (n : Nat) : Prop where
  memory : byteView t.mem = storeWords (s.regs.get .r13) (byteView s.mem) (xyWrites (copyValue s) n)
  pc : t.rip = s.rip + BitVec.ofNat 64 (12*n-(if n = 0 then 0 else 1))
  stable : ∀ r : GPR, r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none
  grants (a : Authority) : FillRights a (s.regs.get .rcx) (s.regs.get .r13) → DataGrants a (fillXY n) s

theorem fill_xy (s : Cpu) (a : Authority) (live : s.ms = none)
    (rights : FillRights a (s.regs.get .rcx) (s.regs.get .r13)) (n : Nat) (bound : n ≤ 6) :
    XYFacts s (execute (fillXY n) s) n ∧ DataGrants a (fillXY n) s := by
  induction n with
  | zero => exact ⟨⟨rfl,by simp [fillXY,execute],fun _ _ => rfl,live,fun _ _ => trivial⟩,trivial⟩
  | succ k ih =>
    let t := execute (fillXY k) s
    have old := ih (by omega)
    have effect := copy_limb_effect t k old.1.live
    have pool := old.1.stable .rcx (by decide)
    have dst := old.1.stable .r13 (by decide)
    have small : k < 6 := by omega
    rw [fillXY,execute_append]
    change XYFacts s (execute (copyLimb k) t) (k+1) ∧ DataGrants a (fillXY k ++ copyLimb k) s
    have data (b : Authority) (r : FillRights b (s.regs.get .rcx) (s.regs.get .r13)) :
        DataGrants b (fillXY k ++ copyLimb k) s := by
      rw [data_grants_append]
      refine ⟨old.1.grants _ r,copy_grants t b k old.1.live ?_ ?_ ?_⟩
      · rw [copyAddress,pool]
        exact r.read ⟨k,small⟩
      · rw [dst]
        exact r.write ⟨k,by omega⟩
      · rw [dst,show 48+8*k = 8*(k+6) by omega]
        exact r.write ⟨k+6,by omega⟩
    refine ⟨⟨?_,?_,?_,?_,data⟩,data _ rights⟩
    · have value : t.mem.readSize .q (copyAddress t k) = copyValue s k := by
        rw [byteView_read64,copyAddress,pool,old.1.memory]
        exact copy_value_unchanged s rights _ ⟨k,small⟩
      rw [effect,copiedMemory,byteView_write64,byteView_write64,value,dst,old.1.memory]
      simp [xyWrites,Nat.mod_eq_of_lt small,storeWords_append,storeWords,wordRegion,pointRegion,
        Crypto.BlsFp12Conjugate.slice,show 48+8*k = 8*(k+6) by omega]
    · rw [effect,old.1.pc]
      dsimp only
      simp only [BitVec.add_assoc,← BitVec.ofNat_add]
      have width : (12*k-(if k = 0 then 0 else 1))+((if k = 0 then 3 else 4)+8) =
          12*(k+1)-(if k+1 = 0 then 0 else 1) := by
        by_cases zero : k = 0 <;> simp [zero,Nat.mul_succ] <;> omega
      rw [Nat.add_assoc, width]
    · intro r different
      rw [effect,Regs.get_set_ne _ _ _ _ (Ne.symm different),old.1.stable r different]
    · rw [effect]
      exact old.1.live

structure ZFacts (s t : Cpu) (dst : Val) (n : Nat) : Prop where
  memory : byteView t.mem = storeWords dst (byteView s.mem) (zWrites n)
  pc : t.rip = s.rip+BitVec.ofNat 64 (7*n)
  cursor : t.regs.get .rcx = dst+BitVec.ofNat 64 (96+8*n)
  stable : ∀ r : GPR, r ≠ .rcx → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem fill_z (s : Cpu) (a : Authority) (dst : Val) (live : s.ms = none)
    (zero : s.regs.get .rax = 0#64) (cursor : s.regs.get .rcx = dst+96#64)
    (write : ∀ i : Fin 18, WriteWord a (dst+BitVec.ofNat 64 (8*i.val))) (n : Nat) (bound : n ≤ 6) :
    ZFacts s (execute (fillZ n) s) dst n ∧ DataGrants a (fillZ n) s := by
  induction n with
  | zero => exact ⟨⟨rfl,by simp [fillZ,execute],cursor,fun _ _ => rfl,live⟩,trivial⟩
  | succ k ih =>
    let t := execute (fillZ k) s
    have old := ih (by omega)
    have effect := zero_limb_effect t old.1.live
    have small : k < 6 := by omega
    have address : t.regs.get .rcx = dst+BitVec.ofNat 64 (8*(k+12)) := by
      rw [old.1.cursor,show 96+8*k = 8*(k+12) by omega]
    rw [fillZ,execute_append,data_grants_append]
    change ZFacts s (execute zeroLimb t) dst (k+1) ∧ DataGrants a (fillZ k) s ∧ DataGrants a zeroLimb t
    refine ⟨⟨?_,?_,?_,?_,?_⟩,old.2,?_⟩
    · rw [effect,byteView_write64,address,old.1.memory,old.1.stable _ (by decide),zero]
      simp [zWrites,Nat.mod_eq_of_lt small,storeWords_append,storeWords,wordRegion,pointRegion,BlsFp12Conjugate.slice]
    · rw [effect,old.1.pc,BitVec.add_assoc,show 7#64 = BitVec.ofNat 64 7 from rfl,← BitVec.ofNat_add]
      congr 2
    · rw [effect,Regs.get_set_same,old.1.cursor,BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add,show 96+8*k+8 = 96+8*(k+1) by omega]
    · intro r other
      rw [effect,Regs.get_set_ne _ _ _ _ (Ne.symm other),old.1.stable r other]
    · rw [effect]
      exact old.1.live
    · refine ⟨⟨_,store_limb_access t _ _ _,word_grant _ true _ ?_⟩,⟨[],rfl,by simp⟩,trivial⟩
      change WriteWord a (t.regs.get .rcx+0#64)
      rw [BitVec.add_zero,address]
      exact write ⟨k+12,by omega⟩

theorem materialized_word (base : Val) (m : Arm64.Memory) (valid : (pointRegion base).Valid)
    (value : Nat → Val) (i : Fin 18) :
    (storeWords base m (xyWrites value 6 ++ zWrites 6)).read64
      (base+BitVec.ofNat 64 (8*i.val)) = infinityWord value i := by
  have unique : ((xyWrites value 6 ++ zWrites 6).map Prod.fst).Nodup := by
    change ((xyWrites (fun _ => 0#64) 6 ++ zWrites 6).map Prod.fst).Nodup
    decide +kernel
  have recorded : (i,infinityWord value i) ∈ xyWrites value 6 ++ zWrites 6 := by
    fin_cases i <;> simp [xyWrites,zWrites,infinityWord]
  exact read_stores valid _ _ _ _ unique recorded

end Crypto.BlsG1Add.Standard.X86_64.ADX
