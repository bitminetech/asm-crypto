import Proofs.BlsAggregate.RISCVPublish
import Proofs.BlsAggregate.RISCVOneReplay
import Proofs.BlsAggregate.RISCVZeroReplay

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsAggregate.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy)
open Crypto.BlsG1Uncompress.RISCV64 (zeroLoop)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.RISCV64 (reg_zero)

structure InitPlace (base sp : Addr) (off : Nat) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 off
  stack : s.reg 2#5 = sp
  code : TextImage riscvInstructions base s
  grants : CodeGrants riscvInstructions base s
  valid : InitGrants base sp
  read : ∀ n < 6, (Access.read (base + 24608#64 + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true
  write : ∀ n < 36, (Access.write (sp + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true

variable {sp : Addr}

theorem InitPlace.more (h : InitPlace base sp off s) (r : Replay riscvInstructions base s e t)
    (pc : t.pc = base + BitVec.ofNat 64 i) (stack : t.reg 2#5 = s.reg 2#5) :
    InitPlace base sp i t := by
  have st := (Walk.scalar h.code wrapper_sail_image r).stable
  exact ⟨pc,stack.trans h.stack,h.code.advance st,(keeps_code r h.code.loaded h.grants).2,h.valid,
    fun n nh => st.keeps_access _ (h.read n nh),fun n nh => st.keeps_access _ (h.write n nh)⟩

theorem InitPlace.public (l : InitPlace base sp off s) (r : InitPlace base sp off t) :
    PublicFlow [0#5,2#5] s t := by
  refine ⟨l.pc.trans r.pc.symm,?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl
  · exact (reg_zero s).trans (reg_zero t).symm
  · exact l.stack.trans r.stack.symm

theorem InitPlace.one (site : OneSite) (l : InitPlace base sp site.offset s) :
    (copiedRegion (site.destination s) 6).Valid ∧
    (copiedRegion (site.destination s) 6).Disjoint (copiedRegion (base + 24608#64) 6) ∧
    ∀ n < 6, (Access.write (site.destination s + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true := by
  cases site <;> simp only [OneSite.destination,l.stack]
  · exact ⟨l.valid.x,l.valid.sepX,fun n hn => l.write n (by omega)⟩
  · refine ⟨l.valid.y,l.valid.sepY,?_⟩
    intro n hn
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show 96 + 8*n = 8*(12+n) by omega]
    exact l.write (12+n) (by omega)

theorem InitPlace.zero (site : ZeroSite) (l : InitPlace base sp (zeroOffset site) s) :
    ∀ n < site.words, (Access.write (site.dest (s.reg 2#5) + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true := by
  intro n hn
  rw [ZeroSite.dest,l.stack,BitVec.add_assoc,← BitVec.ofNat_add]
  cases site <;> simp only [ZeroSite.words,ZeroSite.pairs,ZeroSite.offset] at *
  · rw [show 48 + 8*n = 8*(6+n) by omega];exact l.write (6+n) (by omega)
  · rw [show 144 + 8*n = 8*(18+n) by omega];exact l.write (18+n) (by omega)

def copyStep (site : OneSite) (s : CPU) := runCopy (execute site.setup s) 6
def zeroStep (site : ZeroSite) (s : CPU) := zeroLoop (execute (zeroSetup site) s) site.words

theorem copy_pair (site : OneSite) (l : InitPlace base sp site.offset s) (r : InitPlace base sp site.offset t) :
    ∃ e, e.length ≤ 100 ∧ Walk s e (copyStep site s) ∧ Walk t e (copyStep site t) ∧
    InitPlace base sp (site.loopOffset + 18) (copyStep site s) ∧
    InitPlace base sp (site.loopOffset + 18) (copyStep site t) := by
  obtain ⟨a,c,w⟩ := l.one site
  obtain ⟨b,d,z⟩ := r.one site
  obtain ⟨e,n,x,y⟩ := one_store_paired_with_words site s t l.pc r.pc l.code.loaded r.code.loaded
    l.grants r.grants (l.public r) l.valid.literal a b c d l.read r.read w z
  exact ⟨e,n,.scalar l.code wrapper_sail_image x,.scalar r.code wrapper_sail_image y,
    l.more x (one_store_exit site base s l.pc l.valid.literal a c) (one_saved site s 2#5 (.inl rfl)),
    r.more y (one_store_exit site base t r.pc r.valid.literal b d) (one_saved site t 2#5 (.inl rfl))⟩

theorem clear_pair (site : ZeroSite) (l : InitPlace base sp (zeroOffset site) s)
    (r : InitPlace base sp (zeroOffset site) t) :
    ∃ e, e.length ≤ 100 ∧ Walk s e (zeroStep site s) ∧ Walk t e (zeroStep site t) ∧
    InitPlace base sp (zeroOffset site + 18) (zeroStep site s) ∧
    InitPlace base sp (zeroOffset site + 18) (zeroStep site t) := by
  obtain ⟨e,n,x,y⟩ := zero_store_paired site s t l.pc r.pc l.code.loaded r.code.loaded
    l.grants r.grants (l.public r) (l.zero site) (r.zero site)
  obtain ⟨a,c⟩ := zero_store_exit site base s l.pc
  obtain ⟨b,d⟩ := zero_store_exit site base t r.pc
  exact ⟨e,n,.scalar l.code wrapper_sail_image x,.scalar r.code wrapper_sail_image y,l.more x a c,r.more y b d⟩

theorem init_pair (l : InitPlace base sp 74 s) (r : InitPlace base sp 74 t) :
    ∃ e, e.length ≤ 400 ∧ Walk s e (initDone s) ∧ Walk t e (initDone t) ∧
    InitPlace base sp 180 (initDone s) ∧ InitPlace base sp 180 (initDone t) := by
  obtain ⟨_,a,x,y,l₁,r₁⟩ := copy_pair .infinityX l r
  obtain ⟨_,b,u,v,l₂,r₂⟩ := clear_pair .infinityX l₁ r₁
  obtain ⟨_,c,i,j,l₃,r₃⟩ := copy_pair .infinityY l₂ r₂
  obtain ⟨_,d,k,m,l₄,r₄⟩ := clear_pair .infinityYZ l₃ r₃
  refine ⟨_,?_,((x.append u).append i).append k,((y.append v).append j).append m,l₄,r₄⟩
  simp only [List.length_append]
  omega

#print axioms InitPlace.more
#print axioms InitPlace.public
#print axioms InitPlace.one
#print axioms InitPlace.zero
#print axioms copy_pair
#print axioms clear_pair
#print axioms init_pair

end Crypto.BlsAggregate.RISCV64
