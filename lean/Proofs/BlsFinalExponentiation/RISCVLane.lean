import Proofs.BlsFinalExponentiation.RISCVPreserve

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents aligned_offset)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

structure Cursor (start : CPU) (a : BorrowScope) (sp : Addr) (l : Layout) (off : Nat) (s : CPU) : Prop where
  pc : s.pc = start.pc + BitVec.ofNat 64 off
  stack : s.reg 2#5 = sp
  aligned : sp.toNat % 16 = 0
  available : 3728 ≤ sp.toNat
  child : l.child = stackRegion sp 3728
  valid : l.child.Valid
  pointers : Pointers l s
  resources : Resources start a l s
  result : off = 310 → s.reg 10#5 = 0#64

def lane (start : CPU) (a : BorrowScope) (sp : Addr) (l : Layout) (valid : l.Valid) :
    Lane (machine start a) where
  layout := l
  fits := valid
  cursor := Cursor start a sp l
  idle := fun _ => .nil _
  frame := Frame l
  refl := fun _ => ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  trans := Frame.trans

variable {start s t : CPU} {a : BorrowScope} {sp : Addr} {l : Layout} {st : Stage}

theorem Placed.grants (h : Placed start s.mem) : CodeGrants riscvInstructions start.pc s := by
  refine ⟨h.even .wrapper,(allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro j hj
  exact (allPerm_true_iff _ _ _ _).mp (h.place .wrapper).executable j (by omega)

def setup (st : Stage) (s : CPU) := nativeEvents (observations (segment st) s)

structure Sent (start : CPU) (a : BorrowScope) (l : Layout) (st : Stage) (s : CPU) : Prop where
  launch : Launch start a l st (entered st s)
  path : Path start a s (setup st s) (entered st s)
  mem : (entered st s).mem = s.mem
  stack : (entered st s).reg 2#5 = s.reg 2#5
  platform : Platform s (entered st s)

theorem Cursor.send (h : Cursor start a sp l st.start s) (inputs : st.site.Inputs l s.mem)
    (stride : st.start + argumentBytes st.site = st.call) (next : st.next = st.call + 4)
    (ok : checked st = true) (code : checkFragment riscvInstructions st.start (segment st) = true)
    (aligned : st.next % 2 = 0) : Sent start a l st s := by
  have m := h.resources.placed
  obtain ⟨run,located,mem,keep⟩ := dispatch h.pointers h.pc (m.loaded .wrapper) m.grants stride next ok code
  have stack := keep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have platform : Platform s (entered st s) := by
    rintro r (rfl|rfl) <;> apply keep <;> decide
  have path : Path start a s (setup st s) (entered st s) :=
    .wrapper (m.loaded .wrapper) (m.place .wrapper).executable run
  have frame : Frame l s (entered st s) :=
    ⟨platform,fun p _ => congrArg (fun m => Arm64.Memory.cells m p) mem⟩
  refine ⟨⟨⟨located,by rw [stack,h.stack,h.child],h.valid⟩,h.resources.advance path frame,by rwa [mem],
    by rw [stack,h.stack]; exact h.aligned,by rw [stack,h.stack]; exact h.available,?_⟩,path,mem,stack,platform⟩
  rw [located.link]
  exact aligned_offset (by decide) (m.even .wrapper) aligned

theorem complete_step (valid : l.Valid) (cursor : Cursor start a sp l st.start s)
    (sent : Sent start a l st s) {events : List (List Observation)}
    (run : Path start a (entered st s) events t) (stop : Returned l st.site (entered st s) t) :
    One (lane start a sp l valid) st s t (setup st s ++ events) := by
  have path := sent.path.append run
  have effect : Effect l st.site s.mem t.mem := by rw [← sent.mem]; exact stop.effect
  have frame : Frame l s t := by
    refine ⟨fun r hr => (stop.platform r hr).trans (sent.platform r hr),?_⟩
    intro p held
    exact effect.outside p (fun hit => held (.inl hit))
      (fun hit => held (.inr ⟨st.site.dst,sent.launch.inputs.mutable,hit⟩))
  have after : Cursor start a sp l st.next t :=
    ⟨stop.pc.trans sent.launch.link,stop.stack.trans (sent.stack.trans cursor.stack),cursor.aligned,
      cursor.available,cursor.child,cursor.valid,stop.pointers,cursor.resources.advance path frame,
      fun _ => stop.status⟩
  exact ⟨path,after,frame,effect⟩

theorem step_pair (x y : CPU) (a b : BorrowScope) (sp : Addr) (pc : x.pc = y.pc) (valid : l.Valid)
    (stride : st.start + argumentBytes st.site = st.call) (next : st.next = st.call + 4)
    (code : checkFragment riscvInstructions st.start (segment st) = true)
    (ok : checked st = true) (aligned : st.next % 2 = 0) :
    PairStep (lane x a sp l valid) (lane y b sp l valid) st := by
  intro s t left right u v
  change Cursor x a sp l st.start s at left
  change Cursor y b sp l st.start t at right
  have one := left.send u stride next ok code aligned
  have two := right.send v stride next ok code aligned
  have eqsp := one.stack.trans (left.stack.trans (right.stack.symm.trans two.stack.symm))
  have trace : setup st s = setup st t := by
    unfold setup
    rw [observations_public (s := s) (t := t) (by rw [left.pc,right.pc,pc]) ok]
  obtain ⟨f,g,e,count,p,q,h,k⟩ := child_pair one.launch.toAtCall two.launch.toAtCall eqsp pc
    one.launch.ready two.launch.ready
  refine ⟨f,g,setup st s ++ e,?_,complete_step valid left one p h,?_⟩
  · simp only [List.length_append,setup,nativeEvents,List.length_map,observations_length]
    exact Nat.add_le_add (Nat.le_refl _) count
  · rw [trace]
    exact complete_step valid right two q k

end Crypto.BlsFinalExponentiation.RISCV64
