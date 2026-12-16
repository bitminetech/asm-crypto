import Proofs.BlsG2InSubgroup.RISCVPublic
import Proofs.BlsG2InSubgroup.Flag
import Proofs.BlsG2InSubgroup.RISCVFrame

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)


open Crypto.X25519.Invert.RISCV64 (observations_append dataGrants_append)
theorem run_append (a b : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute,List.foldl_append]

def offset (i : Nat) := BitVec.ofNat 64 (192 + 8 * i)
def scan (n : Nat) := scalar (.addi 5 0 0) 2 :: (List.range n).flatMap foldLimb
def position (pc : Addr) : Nat → Addr
  | 0 => pc+2#64
  | i+1 => position pc i + 8#64

def limbTrace (pc ptr : Addr) (i : Nat) : Trace :=
  [[.fetch pc 4,.read (ptr+offset i) .double],[.fetch (pc+4#64) 4]]
def scanEvents (pc ptr : Addr) : Nat → Trace
  | 0 => [[.fetch pc 2]]
  | i+1 => scanEvents pc ptr i ++ limbTrace (position pc i) ptr i

structure Scanned (s t : CPU) (acc pc : Addr) : Prop where
  pcEq : t.pc = pc
  mem : t.mem = s.mem
  kept : ∀ r : Reg, r ≠ 5 → r ≠ 6 → t.reg r = s.reg r
  value : t.reg 5 = acc

theorem limb_effect (s : CPU) (i : Nat) :
    Scanned s (execute (foldLimb i) s) (s.reg 5 ||| s.mem.read64 (s.reg 9 + offset i)) (s.pc+8#64) ∧
    observations (foldLimb i) s = limbTrace s.pc (s.reg 9) i := by
  constructor
  · constructor
    · change s.pc+4#64+4#64 = _; rw [BitVec.add_assoc];rfl
    · rfl
    · intro r x y
      change (((s.advance 4).put 6 _).advance 4 |>.put 5 _).reg r = _
      by_cases z : r = 0
      · subst r;rfl
      simp only [Crypto.RISCV64.reg_put,if_neg x,if_neg y,if_neg z]
      change ((s.advance 4).put 6 _).reg r = _
      simp only [Crypto.RISCV64.reg_put,if_neg y,if_neg z]
      rfl
    · simp (config := {decide := true}) [foldLimb,offset,scan,accum,execute,Op.step,scalar,
        Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
        Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
        CPU.put,CPU.advance,CPU.reg,Crypto.RISCV64.Width.load,BitVec.add_assoc]
  · rfl

theorem scan_effect (s : CPU) (n : Nat) :
    Scanned s (execute (scan n) s) (accum s.mem (s.reg 9) n) (position s.pc n) ∧
    observations (scan n) s = scanEvents s.pc (s.reg 9) n := by
  induction n with
  | zero =>
    refine ⟨⟨rfl,rfl,?_,?_⟩,rfl⟩
    case refine_2 => simp (config := {decide := true}) [foldLimb,offset,scan,accum,execute,Op.step,scalar,
        Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
        Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
        CPU.put,CPU.advance,CPU.reg,Crypto.RISCV64.Width.load,BitVec.add_assoc]
    intro r x _
    change ((s.advance 2).put 5 _).reg r = _
    by_cases z : r = 0
    · subst r;rfl
    simp only [Crypto.RISCV64.reg_put,if_neg x,if_neg z]
    rfl
  | succ n ih =>
    obtain ⟨a,tr⟩ := ih
    obtain ⟨b,ev⟩ := limb_effect (execute (scan n) s) n
    rw [show scan (n+1) = scan n ++ foldLimb n by simp [scan,List.range_succ],
      run_append,observations_append,tr,ev,a.pcEq,a.kept 9 (by decide) (by decide)]
    refine ⟨⟨by rw [b.pcEq,a.pcEq];rfl,b.mem.trans a.mem,
      fun r x y => (b.kept r x y).trans (a.kept r x y),?_⟩,rfl⟩
    rw [b.value,a.mem,a.kept 9 (by decide) (by decide),a.value];rfl

theorem scan_data (s : CPU) (n : Nat)
    (rd : ∀ i < n, (Access.read (s.reg 9 + offset i) .double).permitted s.mem = true) :
    DataGrants (scan n) s := by
  induction n with
  | zero => exact ⟨rfl,trivial⟩
  | succ n ih =>
    rw [show scan (n+1) = scan n ++ foldLimb n by simp [scan,List.range_succ],dataGrants_append]
    refine ⟨ih (fun i hi => rd i (by omega)),?_,rfl,trivial⟩
    let t := execute (scan n) s
    change [Access.read (t.reg 9 + offset n) .double].all (Access.permitted t.mem) = true
    have h := (scan_effect s n).1
    simp only [t,h.mem,h.kept 9 (by decide) (by decide),List.all_cons,List.all_nil,Bool.and_true]
    exact rd n (by omega)

#print axioms scan_effect
end Crypto.BlsG2InSubgroup.RISCV64
