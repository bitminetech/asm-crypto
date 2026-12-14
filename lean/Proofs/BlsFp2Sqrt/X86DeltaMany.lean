import Proofs.BlsFp2Sqrt.X86ZeroScan
import Proofs.BlsG1Double.SelectMemory

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 byteView_write64 byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.BlsFp2Inverse.X86_64 (region_access)
open Crypto.BlsFp2Mul (fieldRegion read_field_written)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsG1Double (later_read)
open Crypto.ChaCha20.X86_64 (execute)

def deltaRun (n : Nat) : List Instr := (List.range n).flatMap selectDeltaWord
def deltaTrace (pc sp ptr : Val) : Nat → List Event
  | 0 => []
  | n+1 => deltaTrace pc sp ptr n ++ deltaEvents (pc+BitVec.ofNat 64 (18 * n)) sp ptr n

def deltaChoice (s : Cpu) (i : Nat) : Val :=
  (byteView s.mem).read64 ((if s.flags.zf then s.regs.get .rbp else s.regs.get .rsp+48#64) + BitVec.ofNat 64 (8 * i))

def deltaMemory (s : Cpu) (n : Nat) : Arm64.Memory :=
  Crypto.HMACSHA256.ARM64.writeWords (byteView s.mem) (s.regs.get .rsp+48#64) (deltaChoice s) n

structure DeltaRights (a : Authority) (s : Cpu) : Prop where
  source : (fieldRegion (s.regs.get .rbp)).Valid
  target : (fieldRegion (s.regs.get .rsp+48#64)).Valid
  apart : (fieldRegion (s.regs.get .rsp+48#64)).Disjoint (fieldRegion (s.regs.get .rbp))
  grants : ∀ i < 6, DeltaGrants a s i

structure DeltaRun (s t : Cpu) (n : Nat) : Prop where
  memory : byteView t.mem = deltaMemory s n
  pc : t.rip = s.rip+BitVec.ofNat 64 (18 * n)
  flags : t.flags = s.flags
  live : t.ms = none
  registers : ∀ r, r ≠ .rdx → r ≠ .rsi → t.regs.get r = s.regs.get r

private theorem delta_append (n : Nat) : deltaRun (n+1) = deltaRun n ++ selectDeltaWord n := by
  simp [deltaRun,List.range_succ,List.flatMap_append]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem delta_many {a : Authority} (s : Cpu) (live : s.ms = none) (rights : DeltaRights a s)
    (n : Nat) (bound : n ≤ 6) : DeltaRun s (execute (deltaRun n) s) n := by
  induction n with
  | zero => exact ⟨rfl, (BitVec.add_zero _).symm, rfl, live, fun _ _ _ => rfl⟩
  | succ n ih =>
    let p := execute (deltaRun n) s
    have pref := ih (by omega)
    have first := choose_delta p n pref.live
    rw [delta_append, execute_append]
    have rbp : p.regs.get .rbp = s.regs.get .rbp := pref.registers _ (by decide) (by decide)
    have rsp : p.regs.get .rsp = s.regs.get .rsp := pref.registers _ (by decide) (by decide)
    have atTarget : p.regs.get .rsp + BitVec.ofNat 64 (48 + 8 * n) =
        (s.regs.get .rsp+48#64) + BitVec.ofNat 64 (8 * n) := by
      rw [rsp,BitVec.ofNat_add,BitVec.add_assoc]
    have input : p.mem.readSize .q (p.regs.get .rbp + BitVec.ofNat 64 (8 * n)) =
        (byteView s.mem).read64 (s.regs.get .rbp+BitVec.ofNat 64 (8 * n)) := by
      rw [rbp,byteView_read64,pref.memory,deltaMemory]
      exact later_read _ _ _ _ _ _ 6 rights.target rights.source (.inr rights.apart) (Nat.le_refl n) (by omega)
    have old : p.mem.readSize .q (p.regs.get .rsp + BitVec.ofNat 64 (48 + 8 * n)) =
        (byteView s.mem).read64 ((s.regs.get .rsp+48#64)+BitVec.ofNat 64 (8 * n)) := by
      rw [atTarget,byteView_read64,pref.memory,deltaMemory]
      exact later_read _ _ _ _ _ _ 6 rights.target rights.target (.inl rfl) (Nat.le_refl n) (by omega)
    refine ⟨?_, ?_, first.flags.trans pref.flags, first.active, fun r u v => (first.other r u v).trans (pref.registers r u v)⟩
    · rw [first.mem,byteView_write64,input,old,atTarget,pref.memory,pref.flags]
      have selected : (if s.flags.zf then (byteView s.mem).read64 (s.regs.get .rbp+BitVec.ofNat 64 (8 * n))
          else (byteView s.mem).read64 ((s.regs.get .rsp+48#64)+BitVec.ofNat 64 (8 * n))) = deltaChoice s n := by
        unfold deltaChoice
        split <;> rfl
      rw [selected]
      rfl
    · rw [first.pc,pref.pc,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

private theorem delta_lengths (n : Nat) : ((deltaRun n).map Instr.len).sum = 18 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [delta_append,List.map_append,List.sum_append,ih,Nat.mul_succ]; rfl

theorem delta_packet {base : Val} {c : Invocation base} {s : Cpu} (pc : s.rip = base+233#64) (live : s.ms = none)
    (rights : DeltaRights c.authority s) (n : Nat) (bound : n ≤ 6) :
    AllowedPacket base c.authority 233 (deltaRun n) s (deltaTrace s.rip (s.regs.get .rsp) (s.regs.get .rbp) n)
      (execute (deltaRun n) s) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    let u := execute (deltaRun n) s
    have front := ih (by omega)
    have effect := delta_many s live rights n (by omega)
    have stack : u.regs.get .rsp = s.regs.get .rsp := effect.registers _ (by decide) (by decide)
    have input : u.regs.get .rbp = s.regs.get .rbp := effect.registers _ (by decide) (by decide)
    have atPC : u.rip = base+BitVec.ofNat 64 (233+18 * n) := by
      rw [show u.rip = _ from effect.pc,pc,BitVec.ofNat_add,BitVec.add_assoc]
    have permitted : DeltaGrants c.authority u n := by
      have p := rights.grants n (by omega)
      exact ⟨by rw [input]; exact p.readInput, by rw [stack]; exact p.readWork, by rw [stack]; exact p.writeWork⟩
    have span : 233+18 * n+18 ≤ Crypto.Keccak256.byteLength instructionBytes := by
      have imageSize : Crypto.Keccak256.byteLength instructionBytes = 715 := by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel
      rw [imageSize]
      omega
    have tail := delta_allowed c n (233+18 * n) atPC effect.live permitted span
    rw [show u.rip = _ from effect.pc,stack,input] at tail
    rw [delta_append,execute_append]
    exact append_allowed front ((delta_lengths n).symm ▸ tail)

theorem delta_value (s : Cpu) :
    readWords (deltaMemory s 6) (s.regs.get .rsp+48#64) =
      readWords (byteView s.mem) (if s.flags.zf then s.regs.get .rbp else s.regs.get .rsp+48#64) := by
  have stored : deltaMemory s 6 = writeWords (byteView s.mem) (s.regs.get .rsp+48#64)
      (readWords (byteView s.mem) (if s.flags.zf then s.regs.get .rbp else s.regs.get .rsp+48#64)) := by
    unfold deltaMemory writeWords deltaChoice
    simp (config := {decide := true}) [Crypto.HMACSHA256.ARM64.writeWords,nthWord,readWords]
  rw [stored]
  exact read_field_written _ _ _

end Crypto.BlsFp2Sqrt.X86_64
