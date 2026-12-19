import Proofs.BlsMillerLoop.ARMMove

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 800000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

def moving (sq : Bool) (s : Arm64.State) (n : Nat) : Arm64.State :=
  Nat.rec (runDecoded (copyStart sq) s) (fun _ prev => cycle sq prev) n

theorem moving_succ (sq : Bool) (s : Arm64.State) (n : Nat) :
    moving sq s (n+1) = cycle sq (moving sq s n) := rfl

theorem moving_zero (sq : Bool) (s : Arm64.State) : moving sq s 0 = runDecoded (copyStart sq) s := rfl

attribute [local irreducible] moving

structure Progress (b : Buffers) (sq : Bool) (s u : Arm64.State) (n : Nat) : Prop where
  kept : Carried s u
  mem : memory u = moved b sq (memory s) n
  index : u.readReg64 .x9 = BitVec.ofNat 64 (8 * n)
  source : u.readReg64 (fromReg sq) = b.src sq
  stack : u.sp = s.sp
  live : u.status = s.status
  pc : u.pc = if n = 72 then s.pc + (if sq then 24#64 else 28#64) else s.pc + (if sq then 4#64 else 8#64)

variable {b : Buffers} {s : Arm64.State}

theorem progress (v : b.Valid) (a : Pointers b s) (sq : Bool)
    (read : ∀ i : Fin 72, s.mem.canRead (b.src sq + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (write : ∀ i : Fin 72, s.mem.canWrite (b.f + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (bound : n ≤ 72) : Progress b sq s (moving sq s n) n := by
  induction n with
  | zero =>
    rw [moving_zero]
    obtain ⟨src,idx,pc,mem,sp,live,keep⟩ := set_copy a sq
    exact ⟨keep,mem,idx,src,sp,live,pc⟩
  | succ i ih =>
    have hi : i < 72 := by omega
    let u := moving sq s i
    have h : Progress b sq s u i := ih (by omega)
    have atPC : u.pc = s.pc + (if sq then 4#64 else 8#64) := by rw [h.pc,if_neg (by omega)]
    rw [moving_succ]
    have acc : u.readReg64 .x19 = b.f := h.kept.x19.trans a.acc
    have cells : u.mem = moved b sq s.mem i := h.mem
    have rd : u.mem.canRead (u.readReg64 (fromReg sq) + u.readReg64 .x9) 8 = true := by
      rw [cells,h.source,h.index]
      exact writeWords_canRead _ _ _ _ _ _ (read ⟨i,hi⟩)
    have wr : u.mem.canWrite (u.readReg64 .x19 + u.readReg64 .x9) 8 = true := by
      rw [cells,acc,h.index,moved,BlsFp12Conjugate.copyWords,writeWords_canWrite]
      exact write ⟨i,hi⟩
    obtain ⟨_,ok,_,pc,mem,idx,sp,_⟩ := move_word sq u ⟨i,hi⟩ h.index rd wr
    obtain ⟨keep,src⟩ := cycle_saved sq u
    refine ⟨h.kept.trans keep,?_,idx,src.trans h.source,sp.trans h.stack,ok.trans h.live,?_⟩
    · change (cycle sq u).mem = moved b sq s.mem (i+1)
      rw [cycle,mem,cells,acc,h.source,h.index]
      exact moved_step v s.mem sq i hi
    · unfold cycle
      rw [pc,atPC]
      cases sq <;> by_cases last : i+1 = 72 <;> simp [last,BitVec.add_assoc]

theorem Progress.done {sq : Bool} {t : Arm64.State} (h : Progress b sq s t 72) (v : b.Valid) :
    CopyBack b (b.src sq) (memory s) (memory t) ∧ Carried s t ∧
      t.sp = s.sp ∧ t.status = s.status ∧ t.pc = s.pc + (if sq then 24#64 else 28#64) := by
  refine ⟨moved_complete v h.mem,h.kept,h.stack,h.live,?_⟩
  rw [h.pc,if_pos rfl]

theorem copied (v : b.Valid) (a : Pointers b s) (sq : Bool)
    (read : ∀ i : Fin 72, s.mem.canRead (b.src sq + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (write : ∀ i : Fin 72, s.mem.canWrite (b.f + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let t := moving sq s 72
    CopyBack b (b.src sq) (memory s) (memory t) ∧ Carried s t ∧
      t.sp = s.sp ∧ t.status = s.status ∧ t.pc = s.pc + (if sq then 24#64 else 28#64) := by
  have h := progress v a sq read write 72 (by decide)
  exact h.done v

#print axioms moving_succ
#print axioms moving_zero
#print axioms progress
#print axioms Progress.done
#print axioms copied

end Crypto.BlsMillerLoop.ARM64
