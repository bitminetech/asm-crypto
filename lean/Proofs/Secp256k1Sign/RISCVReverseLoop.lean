import Proofs.Secp256k1Sign.RISCVReverse

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Memory)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.Secp256k1.PublicKey.ARM64 (outputWord)

set_option maxRecDepth 20000
set_option maxHeartbeats 3800000

def rCode : Nat → List Op
  | 0 => rSetup
  | n+1 => rCode n ++ rLoop

def sourceR (s : CPU) (n : Nat) := s.reg 2 + 128#64 + BitVec.ofNat 64 (8*(4 - n))
def outputR (s : CPU) (n : Nat) := s.reg 19 + BitVec.ofNat 64 (8*n)
def savedR (s : CPU) := wordsAt s (s.reg 2 + 128#64)

def Separate (s : CPU) : Prop :=
  ∀ i : Fin 32, 32 ≤ (s.reg 2 + 128#64 + BitVec.ofNat 64 i.val - s.reg 19).toNat

structure Reversed (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = writeWords s.mem (s.reg 19) (outputWord (savedR s)) n
  pc : t.pc = s.pc + if n < 4 then 10#64 else 82#64
  src : t.reg 6 = sourceR s n
  dst : t.reg 7 = outputR s n
  limit : t.reg 29 = s.reg 19 + 32#64
  sp : t.reg 2 = s.reg 2
  out : t.reg 19 = s.reg 19
  pool : t.reg 25 = s.reg 25

private theorem setup (s : CPU) : Reversed s (runOps rSetup s) 0 := by
  constructor <;> simp (config := {decide := true}) [rSetup,runOps,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,
    sourceR,outputR,writeWords,BitVec.add_assoc]

private theorem start (s : CPU) :
    runOps rStart s = (s.advance 2).put 6 (s.reg 6 + (-8#64)) := rfl

private theorem finish_word (s : CPU) :
    runOps rEnd s = {s.put 7 (s.reg 7 + 8#64) with
      pc := s.pc + if s.reg 7 + 8#64 = s.reg 29 then 6#64 else -66#64} := by
  simp (config := {decide := true}) [rEnd,runOps,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,
    Crypto.RISCV64.Branch.taken,BitVec.add_assoc]
  split <;> simp [*]

private theorem start_reg (s : CPU) (r : Reg) (h : r ≠ 6#5) :
    (runOps rStart s).reg r = s.reg r := by
  rw [start,Crypto.RISCV64.reg_put]
  by_cases z : r = 0#5
  · subst r; simp; rfl
  · simp [z,h]

private theorem source_read (s : CPU) (sep : Separate s) (n : Nat) (hn : n < 4) (i : Fin 8) :
    32 ≤ (sourceR s (n+1) + BitVec.ofNat 64 i.val - s.reg 19).toNat := by
  unfold sourceR
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact sep ⟨_,by have := i.isLt; omega⟩

private theorem apart (s : CPU) (sep : Separate s) (n : Nat) (hn : n < 4) :
    Apart (sourceR s (n+1)) (outputR s n) := by
  intro i
  have h := source_read s sep n hn i
  have bound : (BitVec.ofNat 64 (8*n)).toNat ≤ 24 := by
    rw [BitVec.toNat_ofNat]; omega
  unfold outputR
  bv_omega

private theorem fresh (s : CPU) (sep : Separate s) (n : Nat) (hn : n < 4) :
    Arm64.rev64 ((writeWords s.mem (s.reg 19) (outputWord (savedR s)) n).read64 (sourceR s (n+1))) =
      outputWord (savedR s) n := by
  have same : (writeWords s.mem (s.reg 19) (outputWord (savedR s)) n).read64 (sourceR s (n+1)) =
      s.mem.read64 (sourceR s (n+1)) := by
    apply read64_eq_of_cells
    intro i
    apply writeWords_outside
    exact Nat.le_trans (by omega) (source_read s sep n hn i)
  rw [same]
  interval_cases n <;> simp [sourceR,outputWord,savedR,wordsAt]

attribute [local irreducible] runOps

theorem reverse_loop (s : CPU) (sep : Separate s) (n : Nat) (hn : n ≤ 4) :
    Reversed s (runOps (rCode n) s) n := by
  induction n with
  | zero => exact setup s
  | succ n ih =>
    have bound : n < 4 := by omega
    let u := runOps (rCode n) s
    let v := runOps rStart u
    let w := runOps rWord v
    have hu : Reversed s u n := ih (by omega)
    have vi : v.reg 6 = sourceR s (n+1) := by
      simp [v,start,Crypto.RISCV64.reg_put]
      change u.reg 6 + 18446744073709551608#64 = _
      rw [hu.src]
      interval_cases n <;> simp [sourceR,BitVec.add_assoc]
    have vo : v.reg 7 = outputR s n := (start_reg u 7 (by decide)).trans hu.dst
    have mem : v.mem = u.mem := by rw [show v = _ from start u]; rfl
    have vp : v.pc = u.pc + 2#64 := by rw [show v = _ from start u]; rfl
    have disj : Apart (v.reg 6) (v.reg 7) := by rw [vi,vo]; exact apart s sep n bound
    obtain ⟨mw,pw,rw'⟩ := reverse_word v disj
    have wo : w.reg 7 = outputR s (n+1) - 8#64 := by
      refine (rw' 7 (by decide)).trans (vo.trans ?_)
      simp [outputR,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    have keep (r : Reg) (a : r ≠ 6#5) (b : r ≠ 28#5) : w.reg r = u.reg r :=
      (rw' r b).trans (start_reg u r a)
    have cond : w.reg 7 + 8#64 = s.reg 19 + 32#64 ↔ ¬ n+1 < 4 := by
      rw [wo,BitVec.sub_add_cancel]
      interval_cases n <;> simp [outputR]
    rw [rCode,run_append,rLoop,run_append,run_append]
    change Reversed s (runOps rEnd w) (n+1)
    rw [finish_word]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change w.mem = _
      rw [show w.mem = _ from mw,vo,vi,mem,hu.memory,fresh s sep n bound,writeWords]
      rfl
    · change w.pc + _ = _
      rw [show w.pc = _ from pw,vp,hu.pc,if_pos bound,keep 29 (by decide) (by decide),hu.limit]
      simp only [cond]
      by_cases done : n+1 < 4 <;> simp [done,BitVec.add_assoc]
    all_goals change (w.put 7 (w.reg 7 + 8#64)).reg _ = _
    all_goals simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
    · exact (rw' 6 (by decide)).trans vi
    · change w.reg 7 + 8#64 = _
      rw [wo,BitVec.sub_add_cancel]
    · exact (keep 29 (by decide) (by decide)).trans hu.limit
    · exact (keep 2 (by decide) (by decide)).trans hu.sp
    · exact (keep 19 (by decide) (by decide)).trans hu.out
    · exact (keep 25 (by decide) (by decide)).trans hu.pool

theorem reverse_output (s : CPU) (sep : Separate s) :
    Emitted s.mem (runOps (rCode 4) s).mem (s.reg 19) (savedR s) := by
  rw [(reverse_loop s sep 4 (by decide)).memory]
  exact emitted_words _ _ _

private theorem setup_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (dst : s.reg 19 = t.reg 19) : observations rSetup s = observations rSetup t := by
  change s.regs[2] = t.regs[2] at sp
  change s.regs[19] = t.regs[19] at dst
  simp (config := {decide := true}) [rSetup,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,dst,sp]

attribute [local irreducible] observations

theorem reverse_loop_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (dst : s.reg 19 = t.reg 19) (a : Separate s) (b : Separate t) (n : Nat) (hn : n ≤ 4) :
    observations (rCode n) s = observations (rCode n) t := by
  induction n with
  | zero => exact setup_public pc sp dst
  | succ n ih =>
    have l := reverse_loop s a n (by omega)
    have r := reverse_loop t b n (by omega)
    rw [rCode,observations_append,observations_append,ih (by omega)]
    congr 1
    exact reverse_public (by rw [l.pc,r.pc,pc]) (by rw [l.src,r.src,sourceR,sourceR,sp])
      (by rw [l.dst,r.dst,outputR,outputR,dst])

end Crypto.Secp256k1.Sign.RISCV64
