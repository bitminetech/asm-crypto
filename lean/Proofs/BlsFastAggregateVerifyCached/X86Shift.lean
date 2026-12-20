import Proofs.BlsFastAggregateVerifyCached.X86Added
import Proofs.BlsFastAggregateVerifyCached.X86RepFamily

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Shift

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (record rd Granted)
open Crypto.ARM64.Imported (DataAccess)


open Crypto.BlsXmd.X86_64 (wr)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFp12Conjugate (copyWords source_word copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Keccak256 (byteLength)

def copied (s : Cpu) : Nat → Cpu
  | 0 => s
  | n+1 => step repMove (copied s n)

def transferTrace (s : Cpu) : Nat → List Event
  | 0 => []
  | n+1 => transferTrace s n ++ [(s.rip,repMove,
      [rd (s.regs.get .rsi+BitVec.ofNat 64 (8*n)),wr (s.regs.get .rdi+BitVec.ofNat 64 (8*n))])]

structure Copied (s t : Cpu) (n : Nat) : Prop where
  memory : byteView t.mem = copyWords (byteView s.mem) (s.regs.get .rdi) (s.regs.get .rsi) n
  pc : t.rip = s.rip
  source : t.regs.get .rsi = s.regs.get .rsi + BitVec.ofNat 64 (8*n)
  target : t.regs.get .rdi = s.regs.get .rdi + BitVec.ofNat 64 (8*n)
  count : t.regs.get .rcx = BitVec.ofNat 64 (18-n)
  dir : t.flags.df = false
  live : t.ms = none
  keep : ∀ r : GPR, r ≠ .rsi → r ≠ .rdi → r ≠ .rcx → t.regs.get r = s.regs.get r

theorem Copied.more {s t : Cpu} {n : Nat} (h : Copied s t n) (fit : n < 18) :
    t.regs.get .rcx ≠ 0#64 := by
  rw [h.count]
  intro bad
  have z := congrArg BitVec.toNat bad
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 18-n < 2^64)] at z
  change 18-n = 0 at z
  omega

theorem copy_prefix (s : Cpu) (count : s.regs.get .rcx = 18#64) (dir : s.flags.df = false) (live : s.ms = none)
    (d : (copiedRegion (s.regs.get .rdi) 18).Valid) (r : (copiedRegion (s.regs.get .rsi) 18).Valid)
    (sep : (copiedRegion (s.regs.get .rdi) 18).Disjoint (copiedRegion (s.regs.get .rsi) 18))
    (n : Nat) (fits : n ≤ 18) : Copied s (copied s n) n := by
  induction n with
  | zero => exact ⟨rfl,rfl,by simp [copied],by simp [copied],count,dir,live,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    have h := ih (by omega)
    have delta : moveDelta (copied s n) = 8#64 := by rw [moveDelta,h.dir];rfl
    have inc : BitVec.ofNat 64 (8*(n+1)) = BitVec.ofNat 64 (8*n) + 8#64 := by
      rw [Nat.mul_succ,BitVec.ofNat_add]
    have dec : BitVec.ofNat 64 (18-n) - 1#64 = BitVec.ofNat 64 (18-(n+1)) := by
      rw [show 18-n = 18-(n+1)+1 by omega,BitVec.ofNat_add,BitVec.add_sub_cancel]
    rw [copied,rep_step _ h.live (h.more fits)]
    refine ⟨?_,h.pc,?_,?_,?_,h.dir,h.live,?_⟩
    · simp only [byteView_write64,byteView_read64,h.memory,h.source,h.target,
        source_word _ _ _ n n 18 d r (.inr sep) le_rfl fits]
      rfl
    · simp (config := {decide := true}) [Regs.get_set_ne,h.source,delta,inc,BitVec.add_assoc]
    · simp (config := {decide := true}) [Regs.get_set_ne,h.target,delta,inc,BitVec.add_assoc]
    · simp only [Regs.get_set_same,h.count,dec]
    · intro reg a b c
      simpa only [Regs.get_set_ne _ _ _ _ (Ne.symm c),Regs.get_set_ne _ _ _ _ (Ne.symm b),Regs.get_set_ne _ _ _ _ (Ne.symm a)]
        using h.keep reg a b c

theorem rep_checked (fast : Bool) : checkedAt fast 898 [repMove] = true := by
  cases fast <;> decide +kernel

theorem step_path {fast : Bool} {base : Val} {auth : Authority} (s : Cpu)
    (image : loaded (bytes fast) base s) (code : CodeAuthority (bytes fast) base auth)
    (pc : s.rip = base+898#64) (live : s.ms = none) (perm : ∀ d ∈ moveData s, Granted auth d) :
    LinkedReplay (repFamily fast base) auth s [(s.rip,repMove,moveData s)] (step repMove s) := by
  have check := rep_checked fast
  simp only [checkedAt,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨parsed,size,fit⟩,_⟩ := check
  have fetch := fetch_loaded image pc fit parsed
  refine .step (r := ()) live fetch rfl rfl ⟨?_,perm⟩ (.nil _)
  rintro _ ⟨j,inside,rfl⟩
  change j < repMove.len at inside
  rw [pc,BitVec.add_assoc,← show BitVec.ofNat 64 898 = 898#64 by rfl,← BitVec.ofNat_add]
  exact code.code _ (by omega)

#print axioms Copied.more
#print axioms copy_prefix
#print axioms rep_checked
#print axioms step_path

end Crypto.BlsFastAggregateVerifyCached.X86_64.Shift
