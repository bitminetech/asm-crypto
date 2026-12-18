import Proofs.BlsMillerAdd.X86Frame
import Proofs.BlsMillerAdd.X86Stage

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 2800000
namespace Crypto.BlsMillerAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.Poly1305.X86_64 (loadWord saveWord execute_append)
open Crypto.BlsG2Double.X86_64 (FeatureProfile wrapperEvents)
open Crypto.BlsG2Add.X86_64 (CanRead CanWrite)
open Crypto.BlsMiller.X86_64 (Path checkFragment wrapper_replay wrapper stream)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.BlsFp12Conjugate (copiedRegion)

structure Loop (s : Cpu) (a : Authority) (total : Nat) : Prop where
  size : total = 24 ∨ total = 36
  counter : s.regs.get .rcx = BitVec.ofNat 64 total
  live : s.ms = none
  target : canonical s.rip = true
  src : (copiedRegion (s.regs.get .rsi) total).Valid
  dst : (copiedRegion (s.regs.get .rdi) total).Valid
  apart : (copiedRegion (s.regs.get .rdi) total).Disjoint (copiedRegion (s.regs.get .rsi) total)
  read : CanRead (copiedRegion (s.regs.get .rsi) total) a
  write : CanWrite (copiedRegion (s.regs.get .rdi) total) a

variable {s t : Cpu} {a b : Authority} {total n : Nat}

theorem Loop.at_round (r : Loop s a total) (fit : n ≤ total) :
    CopyPointers s (copyRounds s n) total n :=
  copy_rounds s total r.size r.counter r.live r.target r.dst r.src r.apart n fit

theorem Loop.grants (r : Loop s a total) (fit : n < total) :
    DataGrants a copyCycle (copyRounds s n) := by
  have x := r.at_round fit.le
  let m := copyRounds s n
  simp only [copyCycle,loadWord,saveWord,DataGrants]
  refine ⟨⟨[⟨false,m.regs.get .rsi,8⟩],?_,?_⟩,⟨⟨[⟨true,m.regs.get .rdi,8⟩],?_,?_⟩,
    ⟨⟨[],rfl,by simp⟩,⟨⟨[],rfl,by simp⟩,⟨⟨[],rfl,by simp⟩,⟨⟨[],rfl,by simp⟩,trivial⟩⟩⟩⟩⟩⟩
  · simp [m,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,fromReg]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j,w,rfl⟩ := hit
    change j < 8 at w
    change canonical (m.regs.get .rsi + _) = true ∧ a.readable _
    rw [show m.regs.get .rsi = _ from x.source,BitVec.add_assoc,← BitVec.ofNat_add]
    exact r.read _ (caller_region_contains_offset _ r.src _ (by change 8 * n + j < 8 * total; omega))
  · rw [step_mov_reg_mem .q .rax _ x.live rfl]
    simp (config := {decide := true}) [m,Crypto.P256.ModAdd.X86_64.dataAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j,w,rfl⟩ := hit
    change j < 8 at w
    change canonical (m.regs.get .rdi + _) = true ∧ a.writable _
    rw [show m.regs.get .rdi = _ from x.target,BitVec.add_assoc,← BitVec.ofNat_add]
    exact r.write _ (caller_region_contains_offset _ r.dst _ (by change 8 * n + j < 8 * total; omega))

theorem cycle_public (s t : Cpu) (live : s.ms = none) (run : t.ms = none)
    (pc : s.rip = t.rip) (x : s.regs.get .rsi = t.regs.get .rsi)
    (y : s.regs.get .rdi = t.regs.get .rdi) : wrapperEvents copyCycle s = wrapperEvents copyCycle t := by
  have shape (q : Cpu) (live : q.ms = none) :
      wrapperEvents copyCycle q =
        [(q.rip,copyCycle[0]!,[⟨false,q.regs.get .rsi,8⟩]),
         (q.rip+3#64,copyCycle[1]!,[⟨true,q.regs.get .rdi,8⟩]),
         (q.rip+6#64,copyCycle[2]!,[]),(q.rip+10#64,copyCycle[3]!,[]),
         (q.rip+14#64,copyCycle[4]!,[]),(q.rip+16#64,copyCycle[5]!,[])] := by
    simp only [copyCycle,loadWord,saveWord,wrapperEvents]
    rw [step_mov_reg_mem .q .rax _ live rfl,step_mov_mem_reg .q _ .rax (by exact live) rfl,
      add_imm _ .rsi (by exact live),add_imm _ .rdi (by exact live),step_dec_reg .d .rcx (by exact live)]
    simp (config := {decide := true}) [Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,BitVec.add_assoc,
      Cpu.setRip,Cpu.setReg,Cpu.setFlags]
  rw [shape s live,shape t run,pc,x,y]

def loopEvents (s : Cpu) : Nat → List Event
  | 0 => []
  | j+1 => loopEvents s j ++ wrapperEvents copyCycle (copyRounds s j)

theorem Loop.public (r : Loop s a total) (q : Loop t b total)
    (pc : s.rip = t.rip) (x : s.regs.get .rsi = t.regs.get .rsi)
    (y : s.regs.get .rdi = t.regs.get .rdi) (fit : n ≤ total) :
    loopEvents s n = loopEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have u := r.at_round (by omega : n ≤ total)
    have v := q.at_round (by omega : n ≤ total)
    rw [loopEvents,loopEvents,ih (by omega),cycle_public _ _ u.live v.live
      (by rw [u.pc,v.pc,pc]) (by rw [u.source,v.source,x]) (by rw [u.target,v.target,y])]

variable [FeatureProfile]

theorem cycles_checked : checkFragment true 297 copyQ = true ∧
    checkFragment true 308 copyCycle = true ∧ checkFragment true 437 copyT = true ∧
    checkFragment true 452 copyCycle = true := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

theorem Loop.path {base : Val} {off : Nat} (r : Loop s a total)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (cert : checkFragment true off copyCycle = true) (code : loaded (stream true) base s)
    (rights : CodeAuthority (stream true) base a) (fit : n ≤ total) :
    LinkedReplay (wrapper true base) a s (loopEvents s n) (copyRounds s n) ∧
      (loopEvents s n).length = n * copyCycle.length := by
  induction n with
  | zero => exact ⟨.nil _,by simp [loopEvents]⟩
  | succ n ih =>
    obtain ⟨prev,len⟩ := ih (by omega)
    have here : (copyRounds s n).rip = base + BitVec.ofNat 64 off := by
      rw [(r.at_round (by omega : n ≤ total)).pc,if_neg (by omega : n ≠ total),BitVec.add_zero,pc]
    obtain ⟨_,step,count,rfl⟩ := wrapper_replay cert here (prev.keeps_code rights code) rights
      (r.grants (by omega : n < total)) (r.at_round fit).live
    exact ⟨prev.append step,by rw [loopEvents,List.length_append,len,count,Nat.succ_mul]⟩

#print axioms Loop.at_round
#print axioms Loop.grants
#print axioms cycle_public
#print axioms Loop.public
#print axioms cycles_checked
#print axioms Loop.path

end Crypto.BlsMillerAdd.X86_64
