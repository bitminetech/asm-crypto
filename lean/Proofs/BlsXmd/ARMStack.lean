import Proofs.BlsXmd.ARMFragments
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.HMACSHA256.ARM64 (saveCode restoreCode savedRegister frameMem enteredState restoreState
  restored_register frameEnterEvents frameReturnEvents save_code_events restore_code_events
  enter_code return_code writeWords_canRead writeWords_word writeWords_outside programAt)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine)
open Crypto.HMACSHA256 (Routine)

structure Stack (s : State) : Prop where
  aligned : s.spAligned = true
  write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true
  read : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true

structure Saved (entry current : State) : Prop where
  sp : current.sp = entry.sp - 96#64
  aligned : current.spAligned = true
  readable : ∀ i : Fin 12, current.mem.canRead (current.sp + BitVec.ofNat 64 (8*i.val)) 8 = true
  values : ∀ i : Fin 12, current.mem.read64 (current.sp + BitVec.ofNat 64 (8*i.val)) =
    entry.readReg64 (savedRegister i.val)

variable {s t u : State} {r : Routine} {base : Address}

theorem Stack.valid (h : Stack s) : (s.sp-96#64) &&& 15#64 = 0#64 := by
  have a : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using h.aligned
  have hsp := congrArg BitVec.toNat a
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and] at hsp ⊢
  change s.sp.toNat &&& (2^4 - 1) = 0 at hsp
  change (s.sp - 96#64).toNat &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod] at hsp ⊢
  rw [BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 2^4 ∣ 2^64),Nat.add_mod,hsp]
  rfl

theorem Stack.saved (h : Stack s) : Saved s (enteredState s 96#64) := by
  refine ⟨rfl,?_,?_,?_⟩
  · change ((s.sp - 96#64) &&& 15#64 == 0#64) = true
    rw [h.valid];rfl
  · intro i
    exact writeWords_canRead s.mem (s.sp-96#64) (fun j => s.readReg64 (savedRegister j))
      12 _ _ (h.read i)
  · intro i
    exact writeWords_word s.mem (s.sp-96#64) (fun j => s.readReg64 (savedRegister j))
      12 i.val i.isLt (by decide)

theorem Saved.keep (h : Saved s t) (sp : u.sp = t.sp) (mem : u.mem = t.mem) : Saved s u := by
  refine ⟨sp.trans h.sp,?_,?_,?_⟩
  · unfold State.spAligned
    rw [sp];exact h.aligned
  · rw [sp,mem];exact h.readable
  · rw [sp,mem];exact h.values

theorem Stack.outside (s : State) (a : Address) (away : 96 ≤ (a - (s.sp-96#64)).toNat) :
    (enteredState s 96#64).mem.cells a = s.mem.cells a :=
  writeWords_outside s.mem (s.sp-96#64) (fun j => s.readReg64 (savedRegister j)) 12 a away

theorem Saved.link (h : Saved s t) : t.mem.read64 (t.sp+8#64) = s.readReg64 .lr :=
  h.values ⟨1,by decide⟩

theorem Saved.restored (h : Saved s t) :
    (restoreState t 96#64).pc = s.readReg64 .lr ∧
    (restoreState t 96#64).sp = s.sp ∧
    (restoreState t 96#64).readReg64 .x0 = t.readReg64 .x0 ∧
    (restoreState t 96#64).mem = t.mem ∧
    ∀ i : Fin 12, (restoreState t 96#64).readReg64 (savedRegister i.val) =
      s.readReg64 (savedRegister i.val) := by
  refine ⟨h.link,?_,rfl,rfl,fun i => (restored_register t 96#64 i).trans (h.values i)⟩
  change t.sp + 96#64 = _
  rw [h.sp,BitVec.sub_add_cancel]

theorem Stack.enter (h : Stack s)
    (checked : checkStraightLine (programAt r) 0 (saveCode 96) = true)
    (pc : s.pc = base) (loaded : (programAt r base).CodeLoaded s.mem) (live : s.status = .Running) :
    Replay (programAt r base) s (saveCode 96) (frameEnterEvents s.pc s.sp 96) (enteredState s 96) := by
  have eq := enter_code s 96 h.aligned h.valid h.write
  have p := fragment checked (s := s) (base := base) (by simpa [addr] using pc) loaded
    (by rw [eq]; exact live)
  rw [save_code_events s 96 h.aligned h.valid h.write,eq] at p
  exact p

theorem Saved.leave (h : Saved s t) {off : Nat}
    (checked : checkStraightLine (programAt r) off (restoreCode 96) = true)
    (pc : t.pc = addr base off) (loaded : (programAt r base).CodeLoaded t.mem)
    (live : t.status = .Running) :
    Replay (programAt r base) t (restoreCode 96) (frameReturnEvents t.pc t.sp 96 (s.readReg64 .lr))
      (restoreState t 96) := by
  have eq := return_code t 96 h.aligned h.readable
  have p := fragment checked pc loaded (by rw [eq]; exact live)
  rw [restore_code_events t 96 h.aligned h.readable,eq,h.link] at p
  exact p

#print axioms Stack.valid
#print axioms Stack.saved
#print axioms Saved.keep
#print axioms Stack.outside
#print axioms Saved.link
#print axioms Saved.restored
#print axioms Stack.enter
#print axioms Saved.leave

end Crypto.BlsXmd.ARM64
