import Proofs.BlsG2Add.X86ZeroFill
import Proofs.BlsG1Double.SelectMemory

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg relative)
open Crypto.Poly1305.X86_64 (execute_append save_word_effect load_word_effect)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsG1Double (later_read)

def copyWord (i : Nat) : List Instr :=
  let w := if i = 0 then 3 else 4
  let off := BitVec.ofNat 64 (8 * i)
  [loadQ .rax (fromReg .rcx off) w,storeQ (fromReg .rdx off) .rax w]

def copyWidth (i : Nat) : Nat := if i = 0 then 6 else 8

theorem copy_word (s : Cpu) (i : Nat) (live : s.ms = none) :
    let t := execute (copyWord i) s
    t.mem = s.mem.writeSize .q (s.regs.get .rdx+BitVec.ofNat 64 (8 * i))
      (s.mem.readSize .q (s.regs.get .rcx+BitVec.ofNat 64 (8 * i))) ∧
    (∀ r ≠ .rax, t.regs.get r = s.regs.get r) ∧ t.ms = none ∧ t.rip = s.rip+BitVec.ofNat 64 (copyWidth i) := by
  let off := BitVec.ofNat 64 (8 * i)
  let w := if i = 0 then 3 else 4
  let t := step (loadQ .rax (fromReg .rcx off) w) s
  have loaded : t = _ := load_word_effect s .rax .rcx off w live
  have stored := save_word_effect t .rdx off .rax w (by rw [loaded]; exact live)
  let out := step (storeQ (fromReg .rdx off) .rax w) t
  change out.mem = _ ∧ (∀ r ≠ .rax, out.regs.get r = s.regs.get r) ∧ out.ms = _ ∧ out.rip = _
  dsimp only [out]
  change step (storeQ (fromReg .rdx off) .rax w) t = _ at stored
  rw [stored,loaded]
  simp [Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc,live]
  refine ⟨rfl, ?_, ?_⟩
  · exact fun r h => Regs.get_set_ne _ _ _ _ (Ne.symm h)
  · by_cases h : i = 0 <;> simp [w,copyWidth,h] <;> rfl

def copied (n : Nat) (s : Cpu) := execute ((List.range n).map copyWord).flatten s

def laneRegion (p : Val) : Region := ⟨p,48⟩

structure CopyFacts (s t : Cpu) (n : Nat) : Prop where
  memory : byteView t.mem = writeWords (byteView s.mem) (s.regs.get .rdx)
    (fun i => s.mem.readSize .q (s.regs.get .rcx+BitVec.ofNat 64 (8 * i))) n
  kept (r : GPR) : r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip+BitVec.ofNat 64 (((List.range n).map copyWidth).sum)

theorem copy_facts (s : Cpu) (live : s.ms = none)
    (src : (laneRegion (s.regs.get .rcx)).Valid) (dst : (laneRegion (s.regs.get .rdx)).Valid)
    (apart : (laneRegion (s.regs.get .rdx)).Disjoint (laneRegion (s.regs.get .rcx)))
    (n : Nat) (fits : n ≤ 6) : CopyFacts s (copied n s) n := by
  induction n with
  | zero => exact ⟨rfl,fun _ _ => rfl,live,by change s.rip = s.rip+0#64; simp⟩
  | succ n ih =>
    let prev := copied n s
    have before := ih (by omega)
    obtain ⟨mem,kept,running,pc⟩ := copy_word prev n before.live
    have shape : copied (n+1) s = execute (copyWord n) prev := by
      simp [copied,prev,List.range_succ,List.map_append,List.flatten_append,execute_append]
    rw [shape]
    refine ⟨?_,fun r h => (kept r h).trans (before.kept r h),running,?_⟩
    · rw [mem,byteView_write64,before.kept .rdx (by decide),before.kept .rcx (by decide)]
      have sameRead : prev.mem.readSize .q (s.regs.get .rcx+BitVec.ofNat 64 (8 * n)) =
          s.mem.readSize .q (s.regs.get .rcx+BitVec.ofNat 64 (8 * n)) := by
        rw [byteView_read64,byteView_read64,before.memory]
        exact later_read _ _ _ _ _ n 6 dst src (.inr apart) (by omega) (by omega)
      rw [sameRead,before.memory]
      rfl
    · rw [pc,show prev.rip = _ from before.pc,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
        List.sum_singleton,BitVec.ofNat_add,BitVec.add_assoc]

end Crypto.BlsG2Add.X86_64
