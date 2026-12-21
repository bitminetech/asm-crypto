import Proofs.KzgVerifyCellKzgProofBatch.RISCVShiftCopy

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Shift.Copy
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

variable {c : Context} {s t : CPU} {p q : Address} {n : Nat}

def supply (c : Context) : Nat → CPU → Prop
  | 0, _ => True
  | n+1,s => Grants c .copy s ∧ supply c n (tick s)

structure Cursor (c : Context) (p q : Address) (n : Nat) (s : CPU) : Prop where
  pc : s.pc = c.base + (if n = 0 then 844#64 else 828#64)
  image : Installed c s
  src : s.reg 14 = p
  dst : s.reg 13 = q
  count : (s.reg 15).toNat = 8*n

attribute [local irreducible] tick

theorem Cursor.path (h : Cursor c p q (n+1) s) (g : supply c (n+1) s) :
    Path c s (observations (code .copy) s) (tick s) := by
  rw [supply] at g
  unfold tick
  exact replay .copy _ (by simpa [offset] using h.pc) h.image g.1

theorem Cursor.next (h : Cursor c p q (n+1) s) (g : supply c (n+1) s) :
    Cursor c (p + 8#64) (q + 8#64) n (tick s) ∧ supply c n (tick s) ∧
    Arrays.Keep s (tick s) ∧ (tick s).reg 25 = s.reg 25 ∧
    (tick s).mem = s.mem.write64 q (s.mem.read64 p) := by
  have path := h.path g
  rw [supply] at g
  obtain ⟨keep,index,mem,fromPtr,pt,rem,loc⟩ := effect s
  rw [h.dst] at mem pt
  rw [h.src] at mem fromPtr
  have count : (s.reg 15 - 8#64).toNat = 8*n := by
    have := (s.reg 15).isLt
    have := h.count
    rw [BitVec.toNat_sub]
    simp only [show (8#64).toNat = 8 by decide]
    omega
  have test : s.reg 15 - 8#64 = 0#64 ↔ n = 0 := by
    constructor
    · intro zero
      rw [zero] at count
      change 0 = 8*n at count
      omega
    · intro zero
      apply BitVec.eq_of_toNat_eq
      rw [count,zero]
      rfl
  refine ⟨⟨?_,Blocks.keep path h.image,fromPtr,pt,?_⟩,g.2,keep,index,mem⟩
  · rw [loc,h.pc,if_neg (Nat.succ_ne_zero n),if_congr test rfl rfl]
    split <;> simp [BitVec.add_assoc]
  · rw [rem,count]

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsG1Neg (copiedMemory)

structure Result (c : Context) (p q : Address) (n : Nat) (s : CPU) (log : Events) (t : CPU) : Prop where
  path : Path c s log t
  keep : Arrays.Keep s t
  index : t.reg 25 = s.reg 25
  data : t.mem = copiedMemory n s.mem p q
  pc : t.pc = c.base + 844#64
  length : log.length = 6*n

theorem Cursor.exit (h : Cursor c p q 0 s) : Result c p q 0 s [] s :=
  ⟨.nil _,by simp [Arrays.Keep],rfl,rfl,h.pc,rfl⟩

theorem Cursor.prepend {f : CPU} {log : Events}
    (h : Cursor c p q (n+1) s) (a : supply c (n+1) s)
    (tail : Result c (p+8#64) (q+8#64) n (tick s) log f) :
    Result c p q (n+1) s (observations (code .copy) s ++ log) f := by
  obtain ⟨_,_,keep,index,mem⟩ := h.next a
  refine ⟨(h.path a).append tail.path,keep.trans tail.keep,tail.index.trans index,?_,tail.pc,?_⟩
  · rw [tail.data,mem,copiedMemory]
  · rw [List.length_append,tail.length]
    change 6 + 6*n = _
    omega

theorem Cursor.paired (h : Cursor c p q n s) (g : Cursor c p q n t)
    (a : supply c n s) (b : supply c n t) :
    ∃ log m k, Result c p q n s log m ∧ Result c p q n t log k := by
  induction n generalizing p q s t with
  | zero => exact ⟨_,_,_,h.exit,g.exit⟩
  | succ n ih =>
    have one := h.next a
    have two := g.next b
    obtain ⟨log,m,k,first,second⟩ := ih one.1 two.1 one.2.1 two.2.1
    have eq := same_trace s t (h.pc.trans g.pc.symm) (h.src.trans g.src.symm) (h.dst.trans g.dst.symm)
    refine ⟨_,m,k,h.prepend a first,?_⟩
    rw [eq]
    exact g.prepend b second

#print axioms Cursor.path
#print axioms Cursor.next
#print axioms Cursor.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Shift.Copy
