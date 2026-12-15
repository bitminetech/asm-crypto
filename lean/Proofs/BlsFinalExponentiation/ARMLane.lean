import Proofs.BlsFinalExponentiation.ARMTables
import Proofs.BlsFinalExponentiation.ARMEntries

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12CyclotomicPow.ARM64 (PlatformFrame)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.AES128CTR.ARM64 (preservesRegisters decoded_register_frame)
open Arm64 (State)

variable {base sp : Word} {l : Layout} {s t u : State} {st : Stage} {events : List InstructionObservation}

def Changed (l : Layout) (p : Word) : Prop :=
  l.child.Contains p ∨ ∃ i : Slot, i ≠ .input ∧ (i.region l).Contains p

structure Frame (l : Layout) (s t : State) : Prop where
  platform : PlatformFrame s t
  cells : ∀ p, ¬Changed l p → t.mem.cells p = s.mem.cells p

theorem Frame.trans (x : Frame l s t) (y : Frame l t u) : Frame l s u :=
  ⟨x.platform.trans y.platform,fun p away => (y.cells p away).trans (x.cells p away)⟩

theorem path_readable (path : LinkedExecution base s events t)
    (p : Word) (n : Nat) (ready : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction path with
  | nil => exact ready
  | @step curr final op routine obs allowed running declared fetched tail ih =>
    apply ih
    cases allowed with
    | localStep admitted => exact BlsFp12Mul.ARM64.local_readable _ admitted curr p n ready
    | call => exact ready
    | pure effects => simpa only [effects.keepsMemory] using ready

theorem Resources.advance (r : Resources base l s) (path : LinkedExecution base s events t)
    (kept : Frame l s t) : Resources base l t := by
  refine ⟨r.placement,r.valid,r.table,r.aligned,fun i => path.keeps_code (r.loaded i),
    r.data.keep r.placement (fun p held => kept.cells p (fun changed => (r.write p changed).2.1 held)),
    fun p hit => path_readable path _ _ (r.tables p hit),
    fun i p hit => path_readable path _ _ (r.inputs i p hit),
    fun p hit => path_readable path _ _ (r.area p hit),?_⟩
  intro p hit
  obtain ⟨write,other⟩ := r.write p hit
  refine ⟨?_,other⟩
  unfold Arm64.Memory.canWrite at *
  rwa [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.keeps_permissions]

structure Cursor (base sp : Word) (l : Layout) (off : Nat) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 off
  live : s.status = .Running
  stack : s.sp = sp
  aligned : s.spAligned = true
  available : 3664 ≤ sp.toNat
  child : l.child = stackRegion sp 3664
  valid : l.child.Valid
  pointers : Pointers l s
  resources : Resources base l s
  result : off = 348 → s.readReg64 .x0 = 0#64

def lane (base sp : Word) (l : Layout) (valid : l.Valid) : Lane (machine base) where
  layout := l
  fits := valid
  cursor := Cursor base sp l
  idle := fun h => Crypto.ARM64.Linked.LinkedExecution.nil _ h.live
  frame := Frame l
  refl := fun _ => ⟨⟨rfl,rfl,rfl,rfl⟩,fun _ _ => rfl⟩
  trans := Frame.trans

theorem entered_platform (st : Stage) (s : State) : PlatformFrame s (entered st s) := by
  let keep := fun n : Nat => n == 18
  have safe : (arguments st.site).all (preservesRegisters keep) = true := by
    rw [arguments, Site.args]
    cases st.site.arg2 <;> rfl
  have h := decoded_register_frame keep (arguments st.site) s safe
  exact ⟨(branch_preserves _ _ 18#5 (by decide)).trans (h.regs 18#5 (by decide)),
    h.vectors,h.fpsr,h.threadPointer⟩

theorem Cursor.launch (h : Cursor base sp l st.start s) (inputs : st.site.Inputs l s.mem)
    (path : LinkedExecution base s events (entered st s))
    (atChild : Located base l st (entered st s))
    (mem : (entered st s).mem = s.mem) (stack : (entered st s).sp = s.sp)
    (fits : st.next < 2^64) (aligned : st.next % 4 = 0) : Launch base l st (entered st s) := by
  have frame : Frame l s (entered st s) :=
    ⟨entered_platform st s,fun p _ => congrArg (fun m => Arm64.Memory.cells m p) mem⟩
  refine ⟨⟨atChild,by rw [stack,h.stack,h.child],h.valid⟩,h.resources.advance path frame,by rwa [mem],
    ?_,by rw [stack,h.stack]; exact h.available,?_⟩
  · unfold State.spAligned
    rw [stack]
    exact h.aligned
  · rw [atChild.link, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits,
      Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod,
      four_of_eight _ h.resources.placement.aligned, aligned]

end Crypto.BlsFinalExponentiation.ARM64
