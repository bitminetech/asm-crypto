import Proofs.BlsG1Add.X86ADXSelectCursor
import Proofs.BlsG1Double.SelectMemory

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5200000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG1Double (later_read)
open Crypto.HMACSHA256.ARM64 (writeWords)

inductive Candidate where
  | first | second | general | doubled | infinity

def Candidate.address : Candidate → Cpu → Val
  | .first, s => s.regs.get .rbx
  | .second, s => s.regs.get .rbp
  | .general, s => s.regs.get .r13+576#64
  | .doubled, s => s.regs.get .r13+288#64
  | .infinity, s => s.regs.get .r13

def choice (fi si u v : Bool) : Candidate :=
  select fi si u v .first .second .general .doubled .infinity

def FlagsFor (s : Cpu) (fi si u v : Bool) : Prop :=
  (s.regs.get .r8 != 0#64) = fi ∧ (s.regs.get .r11 != 0#64) = si ∧
    (s.regs.get .r10 != 0#64) = u ∧ (s.regs.get .r9 != 0#64) = v

private theorem cursor_candidate (s : Cpu) {fi si u v : Bool} (flags : FlagsFor s fi si u v) :
    tracedWord s =
      s.mem.readSize .q ((choice fi si u v).address s+s.regs.get .rdi) := by
  unfold tracedWord cursorAddress
  rw [flags.1,flags.2.1,flags.2.2.1,flags.2.2.2]
  simp only [show (0 : Val) = 0#64 from rfl,BitVec.add_zero]
  have equal (p off : Val) : p+s.regs.get .rdi+off = p+off+s.regs.get .rdi := by
    rw [BitVec.add_assoc,BitVec.add_comm (s.regs.get .rdi),← BitVec.add_assoc]
  rw [equal _ (576 : Val),equal _ (288 : Val)]
  exact (map_select (fun c : Candidate => s.mem.readSize .q (c.address s+s.regs.get .rdi))
    fi si u v .first .second .general .doubled .infinity).symm

structure SelectionRights (s : Cpu) (grants : Authority) : Prop where
  sourceValid : ∀ c : Candidate, (copiedRegion (c.address s) 18).Valid
  outputValid : (copiedRegion (s.regs.get .r12) 18).Valid
  aliases : ∀ c : Candidate, s.regs.get .r12 = c.address s ∨
    (copiedRegion (s.regs.get .r12) 18).Disjoint (copiedRegion (c.address s) 18)
  reads : ∀ c : Candidate, CanRead (copiedRegion (c.address s) 18) grants
  writes : CanWrite (copiedRegion (s.regs.get .r12) 18) grants

def selectLoop (s : Cpu) : Nat → Cpu
  | 0 => s
  | k+1 => execute checkedLoop (selectLoop s k)

def selectionMemory (s : Cpu) (kind : Candidate) (n : Nat) : Arm64.Memory :=
  writeWords (byteView s.mem) (s.regs.get .r12)
    (fun i => (byteView s.mem).read64 (kind.address s+BitVec.ofNat 64 (8 * i))) n

structure LoopFacts (s t : Cpu) (n : Nat) (fi si u v : Bool) : Prop where
  memory : byteView t.mem = selectionMemory s (choice fi si u v) n
  bases : ∀ c : Candidate, c.address t = c.address s
  dst : t.regs.get .r12 = s.regs.get .r12
  cursor : t.regs.get .rdi = BitVec.ofNat 64 (8 * n)
  counter : t.regs.get .r14 = BitVec.ofNat 64 (18 - n)
  live : t.ms = none
  flags : FlagsFor t fi si u v
  pc : t.rip = if n = 18 then s.rip+72#64 else s.rip
  stack : t.regs.get .rsp = s.regs.get .rsp

theorem selection_facts (s : Cpu) {a : Authority} {fi si u v : Bool} (rights : SelectionRights s a)
    (valid : canonical s.rip = true) (live : s.ms = none) (cursor : s.regs.get .rdi = 0#64)
    (count : s.regs.get .r14 = 18#64) (flags : FlagsFor s fi si u v)
    (n : Nat) (bound : n ≤ 18) : LoopFacts s (selectLoop s n) n fi si u v := by
  induction n with
  | zero => exact ⟨rfl,fun _ => rfl,rfl,cursor,count,live,flags,rfl,rfl⟩
  | succ k ih =>
    let t := selectLoop s k
    let next := execute checkedLoop t
    have old : LoopFacts s t k fi si u v := ih (by omega)
    have early : k ≠ 18 := by omega
    have current : canonical t.rip = true := by rw [old.pc,if_neg early]; exact valid
    have step : SelectionStep t next := selection_step t old.live current
    have same (r : GPR) (ha : r ≠ .rax) (hc : r ≠ .rcx) (hd : r ≠ .rdx) (hi : r ≠ .rdi) (h14 : r ≠ .r14) :
        next.regs.get r = t.regs.get r := step.preserved r ha hc hd hi h14
    have rbx := same .rbx (by decide) (by decide) (by decide) (by decide) (by decide)
    have rbp := same .rbp (by decide) (by decide) (by decide) (by decide) (by decide)
    have r12 := same .r12 (by decide) (by decide) (by decide) (by decide) (by decide)
    have r13 := same .r13 (by decide) (by decide) (by decide) (by decide) (by decide)
    have r8 := same .r8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have r9 := same .r9 (by decide) (by decide) (by decide) (by decide) (by decide)
    have r10 := same .r10 (by decide) (by decide) (by decide) (by decide) (by decide)
    have r11 := same .r11 (by decide) (by decide) (by decide) (by decide) (by decide)
    have rsp := same .rsp (by decide) (by decide) (by decide) (by decide) (by decide)
    change LoopFacts s next (k+1) fi si u v
    refine ⟨?_,?_,r12.trans old.dst,?_,?_,step.live,?_,?_,rsp.trans old.stack⟩
    · have nextWord : (byteView t.mem).read64 ((choice fi si u v).address s+BitVec.ofNat 64 (8 * k)) =
          (byteView s.mem).read64 ((choice fi si u v).address s+BitVec.ofNat 64 (8 * k)) := by
        rw [old.memory,selectionMemory]
        exact later_read _ _ _ _ _ _ _ rights.outputValid (rights.sourceValid _) (rights.aliases _) (by omega) (by omega)
      rw [step.memory,byteView_write64,cursor_candidate t old.flags,byteView_read64,old.bases,old.cursor,nextWord,old.memory]
      unfold cursorAddress selectionMemory
      rw [old.dst,old.cursor,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]
      rfl
    · intro c
      have equal : c.address next = c.address t := by cases c <;> simp [Candidate.address,rbx,rbp,r13]
      exact equal.trans (old.bases c)
    · rw [step.cursor,old.cursor,show 8#64 = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
      congr 2
    · rw [step.counter,old.counter]
      apply BitVec.eq_of_toNat_eq
      have lo : 18 - k < 2^64 := by omega
      have hi : 18 - (k+1) < 2^64 := by omega
      simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
      change (2^64-1+(18 - k)) % 2^64 = 18 - (k+1)
      rw [show 2^64-1+(18 - k) = 18 - (k+1)+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
    · unfold FlagsFor
      rw [r8,r9,r10,r11]
      exact old.flags
    · have final : BitVec.ofNat 64 (18 - k) = 1#64 ↔ k+1 = 18 := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        change 18 - k = 1 ↔ k+1 = 18
        omega
      rw [step.pc,old.counter,old.pc,if_neg early]
      simp only [final]

end Crypto.BlsG1Add.Standard.X86_64.ADX
