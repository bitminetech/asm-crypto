import Proofs.BlsG1Mul.X86ZeroGrants
import Proofs.BlsG2Mul.X86StandardOnePhase
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append CodeAuthority)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Add.Standard.X86_64 (fillZ zeroLimb zero_limb_effect WriteWord clearEax clear_register)
open Crypto.BlsG1Mul.Standard.X86_64 (zero_limb_grants)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

structure ZeroFacts (s t : Cpu) (dst : Val) (n : Nat) : Prop where
  memory : byteView t.mem = writeWords (byteView s.mem) dst (fun _ => 0) n
  pc : t.rip = s.rip+BitVec.ofNat 64 (7*n)
  cursor : t.regs.get .rcx = dst+BitVec.ofNat 64 (8*n)
  stable : ∀ r : GPR, r ≠ .rcx → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem zero_fill (s : Cpu) (a : Authority) (dst : Val) (live : s.ms = none)
    (zero : s.regs.get .rax = 0#64) (cursor : s.regs.get .rcx = dst) (n : Nat)
    (write : ∀ i : Fin n, WriteWord a (dst+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    ZeroFacts s (execute (fillZ n) s) dst n ∧ DataGrants a (fillZ n) s := by
  induction n with
  | zero => exact ⟨⟨rfl,by simp [fillZ,execute],by simpa [fillZ,execute] using cursor,
      fun _ _ => rfl,live⟩,trivial⟩
  | succ k ih =>
    let t := execute (fillZ k) s
    have old := ih (fun i => write i.castSucc)
    have effect := zero_limb_effect t old.1.live
    rw [fillZ,execute_append,data_grants_append]
    change ZeroFacts s (execute zeroLimb t) dst (k+1) ∧ DataGrants a (fillZ k) s ∧ DataGrants a zeroLimb t
    refine ⟨⟨?_,?_,?_,?_,?_⟩,old.2,zero_limb_grants t a ?_⟩
    · rw [effect,byteView_write64,old.1.cursor,old.1.memory,old.1.stable _ (by decide),zero]
      rfl
    · rw [effect,old.1.pc,BitVec.add_assoc,show 7#64 = BitVec.ofNat 64 7 from rfl,← BitVec.ofNat_add]
      congr 2
    · rw [effect,Regs.get_set_same,old.1.cursor,BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add,show 8*k+8 = 8*(k+1) by omega]
    · intro r other
      rw [effect,Regs.get_set_ne _ _ _ _ (Ne.symm other),old.1.stable r other]
    · rw [effect]
      exact old.1.live
    · rw [old.1.cursor]
      exact write ⟨k,by omega⟩

namespace InitSite

def zpos : InitSite → Bool → Nat
  | .start, false => 83 | .start, true => 190
  | .round, false => 405 | .round, true => 518
  | .finish, false => 816 | .finish, true => 929
def zslot (k : InitSite) (second : Bool) : Val := k.dst + if second then 144 else 48
def zwidth (k : InitSite) (second : Bool) : Nat := if k = .start ∧ second = false then 5 else 8
def zcount (second : Bool) : Nat := if second then 18 else 6
def zeroSetup (k : InitSite) (second : Bool) : List Instr :=
  [⟨.lea .q .rcx (fromReg .rsp (k.zslot second)),k.zwidth second⟩,clearEax]
def zeroPrep (k : InitSite) (second : Bool) : List Instr := k.zeroSetup second ++ fillZ (zcount second)

theorem zero_image (k : InitSite) (second : Bool) :
    checkFragment (k.zpos second) (k.zeroPrep second) = true := by
  cases k <;> cases second <;> decide +kernel

theorem zero_setup (k : InitSite) (second : Bool) (s : Cpu) (live : s.ms = none) :
    let t := execute (k.zeroSetup second) s
    t.regs.get .rcx = s.regs.get .rsp+k.zslot second ∧ t.regs.get .rax = 0#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip+BitVec.ofNat 64 (k.zwidth second+2) ∧
    t.mem = s.mem ∧ t.ms = none := by
  cases k <;> cases second <;>
    simp (config := {decide := true}) [zeroSetup,zwidth,execute,lea_reg,clearEax,clear_register,
      Regs.get_set_ne,Regs.get_set_same,live,BitVec.add_assoc]

theorem zero_replay {base : Val} {auth : Authority} (s : Cpu) (k : InitSite) (second : Bool)
    (entry : Site base auth s (BitVec.ofNat 64 (k.zpos second)))
    (write : ∀ i : Fin (zcount second), WriteWord auth
      (s.regs.get .rsp+k.zslot second+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    LinkedReplay (family base) auth s (parentTrace (k.zeroPrep second) s) (execute (k.zeroPrep second) s) ∧
    ZeroFacts (execute (k.zeroSetup second) s) (execute (k.zeroPrep second) s)
      (s.regs.get .rsp+k.zslot second) (zcount second) := by
  have setup := k.zero_setup second s entry.live
  have facts := zero_fill (execute (k.zeroSetup second) s) auth _ setup.2.2.2.2.2 setup.2.1 setup.1 _ write
  have grant : DataGrants auth (k.zeroPrep second) s := by
    rw [zeroPrep,data_grants_append]
    exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,facts.2⟩
  have effect : ZeroFacts (execute (k.zeroSetup second) s) (execute (k.zeroPrep second) s)
      (s.regs.get .rsp+k.zslot second) (zcount second) := by
    rw [zeroPrep,execute_append]
    exact facts.1
  exact ⟨fragment_replay (k.zero_image second) entry.pc entry.code entry.access grant effect.live,effect⟩

#print axioms zero_replay
end InitSite
end Crypto.BlsG2Mul.Standard.X86_64
