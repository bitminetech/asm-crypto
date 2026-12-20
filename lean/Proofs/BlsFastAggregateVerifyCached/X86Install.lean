import Proofs.BlsFastAggregateVerifyCached.X86Setup
import Proofs.BlsAggregateKeys.Memory

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64
open Crypto.BlsG1Mul.Standard.X86_64 (copyOne copy_one oneWrites)
open Crypto.BlsG1Add.Standard.X86_64 (copyValue)
open Crypto.BlsG1Add.ARM64 (storeWords)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsG1Double (pointRegion)

set_option maxRecDepth 22000
set_option maxHeartbeats 5500000

theorem stores (s : Cpu) :
    storeWords (s.regs.get .rdx) (byteView s.mem) (oneWrites (copyValue s) 6) =
      copyWords (byteView s.mem) (s.regs.get .rdx) (s.regs.get .rcx) 6 := by
  rfl

open Crypto.BlsG1Add.Standard.X86_64 (zWrites WriteWord fillZ fill_z)
open Crypto.HMACSHA256.ARM64 (writeWords)

theorem clear_words (s : Cpu) (p : Val) :
    storeWords p (byteView s.mem) (zWrites 6) = writeWords (byteView s.mem) (p+96#64) (fun _ => 0) 6 := by
  have addr (i : Fin 6) : p + BitVec.ofNat 64 (8 * (i.val+12)) =
      p + 96#64 + BitVec.ofNat 64 (8 * i.val) := by
    rw [BitVec.add_assoc,← show BitVec.ofNat 64 96 = 96#64 from rfl,← BitVec.ofNat_add]
    rw [show 8 * (i.val+12) = 96 + 8 * i.val by omega]
  have h (i : Nat) (hi : i < 6) : p + BitVec.ofNat 64 (8 * (i+12)) =
      p + 96#64 + BitVec.ofNat 64 (8 * i) := addr ⟨i,hi⟩
  simp only [zWrites,Nat.reduceMod,storeWords,List.cons_append,List.nil_append,
    Crypto.BlsG1Add.ARM64.wordRegion,Crypto.BlsFp12Conjugate.slice,pointRegion,writeWords]
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)]
  simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl,BitVec.add_zero]
  rfl

def initX (s : Cpu) := execute (copyOne 6) (execute startX s)
def initY (s : Cpu) := execute (copyOne 6) (execute startY s)
def initZ (s : Cpu) := execute (fillZ 6) (execute startZ s)

theorem initX_effect (s : Cpu) (live : s.ms = none)
    (sv : (⟨s.rip+21463#64,48⟩ : Region).Valid)
    (dv : (pointRegion (s.regs.get .rsp+0#64)).Valid)
    (sep : (pointRegion (s.regs.get .rsp+0#64)).Disjoint ⟨s.rip+21463#64,48⟩) :
    let t := initX s
    byteView t.mem = copyWords (byteView s.mem) (s.regs.get .rsp+0#64) (s.rip+21463#64) 6 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.rip = s.rip + 57#64 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .rbx = s.regs.get .rbx := by
  obtain ⟨src,dst,mem,sp,pc,ok,out,key,rem,rbx⟩ := first_start s live
  have z := copy_one (execute startX s) ok (by rw [src];exact sv) (by rw [dst];exact dv)
    (by rw [src,dst];exact sep) 6 (by decide)
  have words := z.memory.trans (stores _)
  rw [src,dst,mem] at words
  refine ⟨words,(z.stable _ (by decide)).trans sp,z.live,?_,(z.stable _ (by decide)).trans out,
    (z.stable _ (by decide)).trans key,(z.stable _ (by decide)).trans rem,
    (z.stable _ (by decide)).trans rbx⟩
  rw [initX,z.pc,pc,BitVec.add_assoc];rfl

theorem initY_effect (s : Cpu) (live : s.ms = none)
    (sv : (⟨s.rip+21406#64,48⟩ : Region).Valid)
    (dv : (pointRegion (s.regs.get .rsp+48#64)).Valid)
    (sep : (pointRegion (s.regs.get .rsp+48#64)).Disjoint ⟨s.rip+21406#64,48⟩) :
    let t := initY s
    byteView t.mem = copyWords (byteView s.mem) (s.regs.get .rsp+48#64) (s.rip+21406#64) 6 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.rip = s.rip + 58#64 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .rbx = s.regs.get .rbx := by
  obtain ⟨src,dst,mem,sp,pc,ok,out,key,rem,rbx⟩ := second_start s live
  have z := copy_one (execute startY s) ok (by rw [src];exact sv) (by rw [dst];exact dv)
    (by rw [src,dst];exact sep) 6 (by decide)
  have words := z.memory.trans (stores _)
  rw [src,dst,mem] at words
  refine ⟨words,(z.stable _ (by decide)).trans sp,z.live,?_,(z.stable _ (by decide)).trans out,
    (z.stable _ (by decide)).trans key,(z.stable _ (by decide)).trans rem,
    (z.stable _ (by decide)).trans rbx⟩
  rw [initY,z.pc,pc,BitVec.add_assoc];rfl

theorem initZ_effect (s : Cpu) (live : s.ms = none)
    (a : Authority) (w : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) :
    let t := initZ s
    byteView t.mem = writeWords (byteView s.mem) (s.regs.get .rsp+96#64) (fun _ => 0) 6 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.rip = s.rip + 49#64 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .rbx = s.regs.get .rbx := by
  obtain ⟨dst,zero,sp,pc,mem,ok,out,key,rem,rbx⟩ := clear_start s live
  have z := (fill_z _ a (s.regs.get .rsp) ok zero dst w 6 (by decide)).1
  have words := z.memory.trans (clear_words _ _)
  rw [mem] at words
  refine ⟨words,(z.stable _ (by decide)).trans sp,z.live,?_,(z.stable _ (by decide)).trans out,
    (z.stable _ (by decide)).trans key,(z.stable _ (by decide)).trans rem,
    (z.stable _ (by decide)).trans rbx⟩
  rw [initZ,z.pc,pc,BitVec.add_assoc];rfl

#print axioms stores
#print axioms clear_words
#print axioms initX_effect
#print axioms initY_effect
#print axioms initZ_effect

end Crypto.BlsFastAggregateVerifyCached.X86_64
