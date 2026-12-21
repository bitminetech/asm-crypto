import Proofs.KzgRecoverCellsAndKzgProofs.ARMMoveTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Move
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Path)
open Transform (Keep Log)
open Crypto.BlsG1Neg (copiedMemory)
variable {site : Site} {c : Context} {p q : Address} {n : Nat} {s t : State}

structure Result (site : Site) (c : Context) (p q : Address) (n : Nat) (s : State) (log : Log) (t : State) : Prop where
  path : Path c s log t
  keep : Keep s t
  index : t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28
  data : t.mem = copiedMemory (2*n) s.mem p q
  pc : t.pc = c.base + site.after
  length : log.length = 4*n

attribute [local irreducible] tick

theorem Cursor.exit (h : Cursor site c p q 0 s) : Result site c p q 0 s [] s :=
  ⟨.nil _ h.live,by simp [Keep],⟨rfl,rfl⟩,rfl,h.pc,rfl⟩

theorem Cursor.prepend {f : State} {log : Log}
    (h : Cursor site c p q (n+1) s) (a : supply site (n+1) s)
    (tail : Result site c (p+16#64) (q+16#64) n (tick site s) log f) :
    Result site c p q (n+1) s (decodedEvents (iteration site) s ++ log) f := by
  obtain ⟨_,_,keep,index,mem⟩ := h.next a
  refine ⟨(h.path a).append tail.path,keep.trans tail.keep,
    ⟨tail.index.1.trans index.1,tail.index.2.trans index.2⟩,?_,tail.pc,?_⟩
  · rw [tail.data,mem,pairStep h.fit]
  · rw [List.length_append,tail.length]
    have size : (decodedEvents (iteration site) s).length = 4 := by cases site <;> rfl
    omega

theorem Cursor.paired (h : Cursor site c p q n s) (g : Cursor site c p q n t)
    (a : supply site n s) (b : supply site n t) (sp : s.sp = t.sp) :
    ∃ log m k, Result site c p q n s log m ∧ Result site c p q n t log k := by
  induction n generalizing p q s t with
  | zero => exact ⟨_,_,_,h.exit,g.exit⟩
  | succ n ih =>
    have one := h.next a
    have two := g.next b
    obtain ⟨log,m,k,first,second⟩ := ih one.1 two.1 one.2.1 two.2.1
      (one.2.2.1.1.trans (sp.trans two.2.2.1.1.symm))
    have eq := same_trace site s t (by rw [supply] at a; exact a.1) (by rw [supply] at b; exact b.1)
      (h.pc.trans g.pc.symm) sp (h.src.trans g.src.symm) (h.dst.trans g.dst.symm)
      (BitVec.eq_of_toNat_eq (h.count.trans g.count.symm))
    refine ⟨_,m,k,h.prepend a first,?_⟩
    rw [eq]
    exact g.prepend b second

#print axioms Cursor.exit
#print axioms Cursor.prepend
#print axioms Cursor.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Move
