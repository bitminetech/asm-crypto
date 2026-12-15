import Proofs.BlsKeyCacheFill.RISCVCycle

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

open Crypto.RISCV64 (Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
abbrev Executable (entry s : CPU) :=
  Crypto.Poly1305.RISCV64.CodeGrants ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s

theorem word_grants (s : CPU)
    (read : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (other : (Access.read (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants compareWord s := by
  simpa (config := {decide := true}) [compare_bytes.2.1, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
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
      (s.reg 26#5 + 8#64 + BitVec.ofNat 64 (8*n))
      (s.reg 25#5 + BitVec.ofNat 64 (8*n)) acc (BitVec.ofNat 64 (6-n))
      (s.pc + if n < 6 then 10#64 else 36#64) := by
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
    have pc : (if BitVec.ofNat 64 (6-n) = 1#64 then (s.pc+10#64)+26#64 else s.pc+10#64) =
        s.pc + if n+1 < 6 then 10#64 else 36#64 := by
      have test : (BitVec.ofNat 64 (6-n) = 1#64) ↔ ¬n+1 < 6 := last6 ⟨n,lt⟩
      simp only [test,ite_not]
      split <;> simp [BitVec.add_assoc]
    rw [if_pos lt,count,pc] at k
    simp only [BitVec.add_assoc] at k
    rw [comparisonPrefix,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    exact ⟨_,k⟩
where
  counter6 (j : Fin 6) : BitVec.ofNat 64 (6-j.val) - 1#64 = BitVec.ofNat 64 (6-(j.val+1)) := by
    revert j;decide +kernel
  last6 (j : Fin 6) : (BitVec.ofNat 64 (6-j.val) = 1#64) ↔ ¬j.val+1 < 6 := by
    revert j;decide +kernel

def Read (s : CPU) (p : Word) (n : Nat) := ∀ i < n,
  (Access.read (p+BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

theorem compare_prefix_path (entry s : CPU) (code : Loaded (imagesAt entry) s.mem)
    (exec : Executable entry s) (site : s.pc = entry.pc+94#64)
    (left : Read s (s.reg 26#5+8#64) 6) (right : Read s (s.reg 25#5) 6)
    (n : Nat) (bound : n ≤ 6) :
    Replay (imagesAt entry) s (comparisonEvents s n) (comparisonPrefix s n) := by
  induction n with
  | zero =>
    exact fragment_replay (fragments entry).2.2.2.2.2.1 site code exec
      (by rw [compare_bytes.1]; exact ⟨rfl,rfl,rfl,rfl,trivial⟩)
  | succ n ih =>
    have path := ih (by omega)
    obtain ⟨_,k⟩ := comparison_effect s n (by omega)
    have pc : (comparisonPrefix s n).pc = entry.pc+104#64 := by
      rw [k.atPC,if_pos (by omega : n < 6),site,BitVec.add_assoc];rfl
    have rights := word_grants (comparisonPrefix s n)
      (by rw [k.lhs,k.memory];exact left n bound) (by rw [k.rhs,k.memory];exact right n bound)
    exact path.append (fragment_replay (fragments entry).2.2.2.2.2.2.1 pc
      (path.keeps_code code) (path.keeps_exec exec) rights)

def compareTrace (s : CPU) := comparisonEvents s 6 ++ observations compareEnd (comparison s)

theorem compare_path (entry s : CPU) (code : Loaded (imagesAt entry) s.mem)
    (exec : Executable entry s) (site : s.pc = entry.pc+94#64)
    (left : Read s (s.reg 26#5+8#64) 6) (right : Read s (s.reg 25#5) 6) :
    Replay (imagesAt entry) s (compareTrace s) (checkedKey s) := by
  have path : Replay (imagesAt entry) s (comparisonEvents s 6) (comparison s) :=
    compare_prefix_path entry s code exec site left right 6 (by decide)
  have pc : (comparison s).pc = entry.pc+130#64 := by
    rw [(compare_all s).atPC,site,BitVec.add_assoc];rfl
  exact path.append (fragment_replay (fragments entry).2.2.2.2.2.2.2.1 pc
    (path.keeps_code code) (path.keeps_exec exec) (by rw [compare_bytes.2.2];exact ⟨rfl,trivial⟩))

end Crypto.BlsKeyCacheFill.RISCV64
