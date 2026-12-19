import Proofs.BlsMillerLoop.X86Word

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)

private theorem index_done (i : Nat) (hi : i < 72) :
    decide (BitVec.ofNat 64 (8 * i) + 8#64 = 576#64) = decide (i + 1 = 72) := by
  have h : ∀ j : Fin 72, decide (BitVec.ofNat 64 (8 * j.val) + 8#64 = 576#64) =
    decide (j.val+1 = 72) := by decide +kernel
  exact h ⟨i,hi⟩

def copyJump (sq : Bool) : Instr := ⟨.jcc .ne (if sq then -21#64 else -24#64),2⟩

def cycle (sq : Bool) (s : Cpu) := X86.step (copyJump sq) (execute (copyBody sq) s)

theorem copy_shape (sq : Bool) : copy sq = [clear] ++ copyBody sq ++ [copyJump sq] := rfl

theorem set_copy (s : Cpu) (live : s.ms = none) :
    let t := X86.step clear s
    t.regs.get .rax = 0#64 ∧ t.rip = s.rip + 2#64 ∧ t.mem = s.mem ∧
      t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ Carried s t := by
  dsimp only
  rw [clear,Crypto.HMACSHA256.X86_64.xor_accumulator _ live]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try apply Carried.mk
  all_goals simp (config := {decide := true}) [Cpu.undefBit,Regs.get_set_ne,live]

variable {s : Cpu} {b : Buffers}

theorem origin_eq (a : Pointers b s) (sq : Bool) : origin s sq = b.src sq := by
  cases sq <;> simp [origin,a.work,Buffers.src,Buffers.temp]

theorem move_word (sq : Bool) (i : Fin 72) (live : s.ms = none) (ptr : Pointers b s)
    (idx : s.regs.get .rax = BitVec.ofNat 64 (8 * i.val)) (safe : canonical s.rip = true) :
    let t := cycle sq s
    memory t = (memory s).write64 (b.f + BitVec.ofNat 64 (8 * i.val))
      ((memory s).read64 (b.src sq + BitVec.ofNat 64 (8 * i.val))) ∧
    t.rip = (if i.val+1 = 72 then s.rip + (if sq then 21#64 else 24#64) else s.rip) ∧
    t.regs.get .rax = BitVec.ofNat 64 (8*(i.val+1)) ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.ms = none ∧ Carried s t := by
  let u := execute (copyBody sq) s
  obtain ⟨mem,pc,ok,ix,k,flag⟩ := body_effect s sq live
  have target : u.rip + 2#64 + (if sq then -21#64 else -24#64) = s.rip := by
    unfold u
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    cases sq <;> exact BitVec.add_zero _
  rw [idx,index_done i.val i.isLt] at flag
  dsimp only [cycle,copyJump]
  rw [step_jcc _ _ ok (fun _ => by rw [target];exact safe)]
  have kept : Carried s u :=
    ⟨k .rbx (by decide) (by decide),k .r13 (by decide) (by decide),k .r15 (by decide) (by decide),
    k .rbp (by decide) (by decide),k .r12 (by decide) (by decide),k .r14 (by decide) (by decide)⟩
  refine ⟨?_,?_,?_,k .rsp (by decide) (by decide),ok,
    ⟨kept.rbx,kept.r13,kept.r15,kept.rbp,kept.r12,kept.r14⟩⟩
  · change byteView u.mem = _
    unfold u
    rw [mem,byteView_write64,byteView_read64,idx,origin_eq ptr,ptr.acc]
    rfl
  · unfold u at target
    simp only [Cc.eval,flag,pc]
    by_cases last : i.val+1 = 72 <;> cases sq <;> simp [last,BitVec.add_assoc] <;> rfl
  · change u.regs.get .rax = _
    unfold u
    rw [ix,idx,Nat.mul_succ,BitVec.ofNat_add]

#print axioms copy_shape
#print axioms set_copy
#print axioms origin_eq
#print axioms move_word

end Crypto.BlsMillerLoop.X86_64
