import Proofs.KzgVerifyCellKzgProofBatch.RISCVKeyCompareResult

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
open Crypto.BlsKeyCacheFill (Word)
open Crypto.RISCV64 (CPU Access)
open Crypto.AES128CTR.RISCV64 (Op observations observations_length DataGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Blocks (Context Path)

theorem word_grants (s : CPU)
    (read : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (other : (Access.read (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants compareWord s := by
  simpa (config := {decide := true}) [compareWord,body,back, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar,
     Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, read, other] using And.intro read other

def comparisonPrefix (s : CPU) : Nat → CPU
  | 0 => execute compareStart s
  | n+1 => execute compareWord (comparisonPrefix s n)

def comparisonEvents (s : CPU) : Nat → List (List Access)
  | 0 => observations compareStart s
  | n+1 => comparisonEvents s n ++ observations compareWord (comparisonPrefix s n)

theorem comparison_effect (s : CPU) (n : Nat) (bound : n ≤ 6) :
    ∃ acc, Compared s (comparisonPrefix s n)
      (s.reg 15#5 + BitVec.ofNat 64 (8*n))
      (s.reg 26#5 + BitVec.ofNat 64 (8*n)) acc (BitVec.ofNat 64 (6-n))
      (s.pc + if n < 6 then 8#64 else 34#64) := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    simpa [comparisonPrefix] using compare_initial s
  | succ n ih =>
    obtain ⟨acc,h⟩ := ih (by omega)
    have k := h.stepWord
    have lt : n < 6 := by omega
    have count : BitVec.ofNat 64 (6-n) - 1#64 = BitVec.ofNat 64 (6-(n+1)) :=
      counter6 ⟨n,lt⟩
    have pc : (if BitVec.ofNat 64 (6-n) = 1#64 then (s.pc+8#64)+26#64 else s.pc+8#64) =
        s.pc + if n+1 < 6 then 8#64 else 34#64 := by
      have test : (BitVec.ofNat 64 (6-n) = 1#64) ↔ ¬n+1 < 6 := last6 ⟨n,lt⟩
      simp only [test,ite_not]
      split <;> simp [BitVec.add_assoc]
    rw [if_pos lt,count,pc] at k
    simp only [BitVec.add_assoc] at k
    rw [comparisonPrefix,Nat.mul_succ,BitVec.ofNat_add]
    exact ⟨_,k⟩
where
  counter6 (j : Fin 6) : BitVec.ofNat 64 (6-j.val) - 1#64 = BitVec.ofNat 64 (6-(j.val+1)) := by
    revert j;decide +kernel
  last6 (j : Fin 6) : (BitVec.ofNat 64 (6-j.val) = 1#64) ↔ ¬j.val+1 < 6 := by
    revert j;decide +kernel

def Read (s : CPU) (p : Word) (n : Nat) := ∀ i < n,
  (Access.read (p+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

variable {c : Context} {s t : CPU}

theorem Check.prefix (h : Check c s) (left : Read s (first s) 6) (right : Read s (second s) 6)
    (n : Nat) (bound : n ≤ 6) :
    Path c s (comparisonEvents s n) (comparisonPrefix s n) := by
  induction n with
  | zero =>
    exact replay .start s h.pc h.image ⟨rfl,rfl,rfl,rfl,trivial⟩
  | succ n ih =>
    have path := ih (by omega)
    obtain ⟨_,k⟩ := comparison_effect s n (by omega)
    have pc : (comparisonPrefix s n).pc = c.base+278#64 := by
      rw [k.atPC,if_pos (by omega : n < 6),h.pc,BitVec.add_assoc]
      rfl
    have rights := word_grants (comparisonPrefix s n)
      (by rw [k.lhs,k.memory];exact left n bound) (by rw [k.rhs,k.memory];exact right n bound)
    exact path.append (replay .word _ pc (Blocks.keep path h.image) rights)

def compareTrace (s : CPU) := comparisonEvents s 6 ++ observations compareEnd (comparison s)

theorem Check.path (h : Check c s) (left : Read s (first s) 6) (right : Read s (second s) 6) :
    Path c s (compareTrace s) (checked s) := by
  have path : Path c s (comparisonEvents s 6) (comparison s) := h.prefix left right 6 (by decide)
  have pc : (comparison s).pc = c.base+304#64 := by
    rw [(compare_all s).atPC,h.pc,BitVec.add_assoc]
    rfl
  exact path.append (replay .finish _ pc (Blocks.keep path h.image) ⟨rfl,trivial⟩)

theorem compareStart_public (pc : s.pc = t.pc) :
    observations compareStart s = observations compareStart t := by
  unfold compareStart
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,pc]

theorem compareWord_public (pc : s.pc = t.pc) (a29 : s.reg 29#5 = t.reg 29#5) (a30 : s.reg 30#5 = t.reg 30#5) :
    observations compareWord s = observations compareWord t := by
  unfold compareWord body back
  have r29 : s.regs[29] = t.regs[29] := a29
  have r30 : s.regs[30] = t.regs[30] := a30
  simp (config := {decide := true}) [
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,r29,r30,pc]

theorem compareEnd_public (pc : s.pc = t.pc) :
    observations compareEnd s = observations compareEnd t := by
  unfold compareEnd
  simp (config := {decide := true}) [
    observations,Op.accesses,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,pc]

theorem comparison_public (pc : s.pc = t.pc) (entry : s.reg 15#5 = t.reg 15#5)
    (key : s.reg 26#5 = t.reg 26#5) (n : Nat) (bound : n ≤ 6) :
    comparisonEvents s n = comparisonEvents t n := by
  induction n with
  | zero => exact compareStart_public pc
  | succ n ih =>
    obtain ⟨_,l⟩ := comparison_effect s n (by omega)
    obtain ⟨_,k⟩ := comparison_effect t n (by omega)
    rw [comparisonEvents,comparisonEvents,ih (by omega),compareWord_public (s := comparisonPrefix s n)
      (t := comparisonPrefix t n) (by rw [l.atPC,k.atPC,pc]) (by rw [l.lhs,k.lhs,entry])
      (by rw [l.rhs,k.rhs,key])]

theorem compare_public (pc : s.pc = t.pc) (entry : s.reg 15#5 = t.reg 15#5)
    (key : s.reg 26#5 = t.reg 26#5) : compareTrace s = compareTrace t := by
  rw [compareTrace,compareTrace,comparison_public pc entry key 6 le_rfl,
    compareEnd_public (s := comparison s) (t := comparison t) (by rw [(compare_all s).atPC,(compare_all t).atPC,pc])]


theorem comparison_length (s : CPU) (n : Nat) : (comparisonEvents s n).length = 4 + 8*n := by
  induction n with
  | zero => rw [comparisonEvents,observations_length];rfl
  | succ n ih =>
    rw [comparisonEvents,List.length_append,ih,observations_length,Nat.mul_succ,← Nat.add_assoc]
    rfl

theorem compare_length (s : CPU) : (compareTrace s).length = 53 := by
  rw [compareTrace,List.length_append,comparison_length,observations_length]
  rfl

theorem Check.paired (h : Check c s) (g : Check c t)
    (lhs : first s = first t) (rhs : second s = second t)
    (a : Read s (first s) 6) (b : Read s (second s) 6)
    (d : Read t (first t) 6) (e : Read t (second t) 6) :
    ∃ log, Path c s log (checked s) ∧ Path c t log (checked t) ∧ log.length = 53 := by
  have same := compare_public (h.pc.trans g.pc.symm) lhs rhs
  exact ⟨_,h.path a b,same.symm ▸ g.path d e,compare_length s⟩

#print axioms Check.paired
#print axioms Check.path
#print axioms compare_public
#print axioms compare_length
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
