import Proofs.X25519.ARM64WorkChain
import Proofs.X25519.ARM64SwapResources

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame preservesRegisters)
open Crypto.Poly1305.ARM64 (localInstruction checkStraightLine_permitted call_state)
open Crypto.X25519.Mul.Standard.ARM64 (scratch StackRead StackWrite)
open Crypto.X25519Cswap (maskWord)
open Crypto.Baseline (Region)

set_option maxRecDepth 8192 in
theorem prepare_frame (i : Fin 24) (s : Arm64.State) :
    RegisterFrame nativeSaved s (runDecoded (planAt i).prepare s) := by
  apply decoded_register_frame
  have check : ∀ i : Fin 24, ((planAt i).prepare.all (preservesRegisters nativeSaved)) = true := by
    decide +kernel
  exact check i

theorem callee_keeps (i : Fin 24) (s : Arm64.State) (r : BitVec 5)
    (notLink : r ≠ 30#5) :
    (callee i s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [callee, callInstr, call_state]
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, notLink]

theorem InvokedSwap.keeps_reg {base : BitVec 64} {i : Fin 24} {s out : Arm64.State}
    {left right : Slot} {swap : Bool} (run : InvokedSwap base i left right swap s out) (r : BitVec 5)
    (saved : nativeSaved r.toNat = true) (notLink : r ≠ 30#5) :
    out.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
  (run.effect.registers.regs r saved).trans
    ((callee_keeps i _ r notLink).trans ((prepare_frame i s).regs r saved))

theorem InvokedWork.keeps_reg {base : BitVec 64} {i : Fin 24} {s out : Arm64.State} {job : Work}
    (run : InvokedWork base i job s out) (r : BitVec 5)
    (saved : nativeSaved r.toNat = true) (notLink : r ≠ 30#5) :
    out.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  obtain ⟨intermediate, _, path, _, _, _, frame⟩ := run.lowered
  have help := replay_state path
  subst intermediate
  exact (frame.regs r saved).trans
    ((callee_keeps i _ r notLink).trans ((prepare_frame i s).regs r saved))

theorem WorkCalls.keeps_reg {base : BitVec 64} {s out : Arm64.State} {i n : Nat}
    (calls : WorkCalls base i n s out) (r : BitVec 5)
    (saved : nativeSaved r.toNat = true) (notLink : r ≠ 30#5) :
    out.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction calls with
  | nil => rfl
  | cons _ first _ ih => exact ih.trans (first.keeps_reg r saved notLink)

theorem swap_prepared_access (i : Fin 24) {s : Arm64.State} {left right : Slot}
    (plan : planAt i = .swap left right) (slots : StackSlots s) (stack : (⟨s.sp, 512⟩ : Region).Valid)
    (different : left ≠ right) :
    Crypto.X25519Cswap.ARM64.FieldAccess (swapPrepared i s) := by
  let ready := runDecoded (planAt i).prepare s
  obtain ⟨args, _, beforeMem, _, _⟩ := (planAt i).prepare_effect s
  obtain ⟨_, a0, a1, a2, _, afterMem, _⟩ := callee_registers i ready
  have arguments : (CallPlan.swap left right).arguments s ready := by
    change (planAt i).arguments s ready at args
    rwa [plan] at args
  obtain ⟨⟨x0, x1⟩, x2⟩ := arguments
  exact swap_access slots stack different (afterMem.trans beforeMem)
    ⟨⟨a0.trans x0, a1.trans x1⟩, a2.trans x2⟩

theorem swapPrepared_memory (i : Fin 24) (s : Arm64.State) :
    (swapPrepared i s).mem = s.mem :=
  ((callee_registers i _).2.2.2.2.2.1).trans ((planAt i).prepare_effect s).2.2.1

theorem swapPrepared_stack (i : Fin 24) (s : Arm64.State) :
    (swapPrepared i s).sp = s.sp :=
  ((callee_registers i _).2.2.2.2.1).trans ((planAt i).prepare_effect s).2.1

theorem swapPrepared_mask {i : Fin 24} {s : Arm64.State} {left right : Slot}
    (plan : planAt i = .swap left right) :
    (swapPrepared i s).readReg64 .x2 = s.readReg64 .x19 := by
  let ready := runDecoded (planAt i).prepare s
  have arg : (planAt i).arguments s ready := ((planAt i).prepare_effect s).1
  rw [plan] at arg
  exact ((callee_registers i ready).2.2.2.1).trans arg.2

theorem InvokedSwap.image_kept {base : BitVec 64} {i : Fin 24} {s out : Arm64.State}
    {left right : Slot} {swap : Bool} (run : InvokedSwap base i left right swap s out)
    {loaded : Arm64.Program} (code : loaded.CodeLoaded s.mem) : loaded.CodeLoaded out.mem := by
  obtain ⟨ready, _, _, path, _, body⟩ := run.trace
  have exactReady := replay_state path
  subst ready
  have mem := swapPrepared_memory i s
  have forms := checkStraightLine_permitted Crypto.X25519Cswap.ARM64.image_checked
  exact replay_keeps_other_image body forms (mem.symm ▸ code)

theorem InvokedSwap.ready {base : BitVec 64} {i : Fin 24} {s out : Arm64.State}
    {left right : Slot} {swap : Bool} (run : InvokedSwap base i left right swap s out)
    (ready : WorkReady base s) (stack : (⟨s.sp, 512⟩ : Region).Valid)
    (apart : left ≠ right) (mask : s.readReg64 .x19 = maskWord swap) : WorkReady base out := by
  have access := swap_prepared_access i run.first ready.slots stack apart
  have maskArg := (swapPrepared_mask run.first).trans mask
  have grants := swap_body_keeps_grants (swapPrepared i s) swap access maskArg
  obtain ⟨prepared, _, _, path, _, body⟩ := run.trace
  have prepareExact := replay_state path
  subst prepared
  have serial : out = Crypto.X25519Cswap.ARM64.execute (swapPrepared i s) := replay_state body
  have sameSp := run.effect.stack.trans (swapPrepared_stack i s)
  have reads (p : BitVec 64) (n : Nat) (readable : s.mem.canRead p n = true) :
      out.mem.canRead p n = true := by
    rw [serial]
    apply grants.1
    rwa [swapPrepared_memory]
  have writes (p : BitVec 64) (n : Nat) : out.mem.canWrite p n = s.mem.canWrite p n := by
    rw [serial, grants.2, swapPrepared_memory]
  refine ⟨run.image_kept ready.top, fun job => run.image_kept (ready.bodies job), ⟨?_, ?_⟩, ?_,
    ⟨?_, ?_⟩, run.effect.live⟩
  · intro slot offset
    rw [sameSp]
    exact reads _ _ (ready.slots.reads slot offset)
  · intro slot offset
    rw [sameSp, writes]
    exact ready.slots.writes slot offset
  · unfold Arm64.State.spAligned
    rw [sameSp]
    exact ready.aligned
  · intro offset
    rw [scratch, sameSp]
    exact reads _ _ (ready.stack.1 offset)
  · intro offset
    rw [scratch, sameSp, writes]
    exact ready.stack.2 offset

theorem InvokedWork.image_kept {base : BitVec 64} {i : Fin 24} {s out : Arm64.State}
    {job : Work} (run : InvokedWork base i job s out)
    {loaded : Arm64.Program} (code : loaded.CodeLoaded s.mem) : loaded.CodeLoaded out.mem := by
  obtain ⟨ready, _, prep, _, ⟨_, body⟩, _, _⟩ := run.lowered
  have exactReady := replay_state prep
  subst ready
  have mem := swapPrepared_memory i s
  exact replay_keeps_other_image body (allWorkLocal job) (mem.symm ▸ code)

theorem WorkCalls.image_kept {base : BitVec 64} {s out : Arm64.State} {i n : Nat}
    (calls : WorkCalls base i n s out) {loaded : Arm64.Program}
    (code : loaded.CodeLoaded s.mem) : loaded.CodeLoaded out.mem := by
  induction calls with
  | nil => exact code
  | cons _ front _ ih => exact ih (front.image_kept code)

theorem WorkCalls.keeps_sp {base : BitVec 64} {s out : Arm64.State} {i n : Nat}
    (calls : WorkCalls base i n s out) : out.sp = s.sp := by
  induction calls with
  | nil => rfl
  | cons _ front _ ih =>
    obtain ⟨_, _, _, _, _, effect, _⟩ := front.lowered
    exact ih.trans effect.sp

private theorem outside_slot_delta (p sp : BitVec 64) (slot : Slot)
    (outside : 32 ≤ (p - (sp + BitVec.ofNat 64 slot.offset)).toNat) :
    ¬(Crypto.X25519Cswap.fieldRegion (sp + BitVec.ofNat 64 slot.offset)).Contains p := by
  intro hit
  obtain ⟨i, point⟩ := disclosure_region_offset _ _ hit
  have bounded : i.val < 2 ^ 64 := by
    have h := i.isLt
    change i.val < 32 at h
    omega
  change p = (sp + BitVec.ofNat 64 slot.offset) + BitVec.ofNat 64 i.val at point
  rw [point, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded] at outside
  exact Nat.not_lt_of_ge outside i.isLt

theorem InvokedSwap.slot_frame {base : BitVec 64} {i : Fin 24} {s out : Arm64.State}
    {left right : Slot} {swap : Bool} (run : InvokedSwap base i left right swap s out)
    (p : BitVec 64) (outside : ∀ slot : Slot, 32 ≤ (p - (s.sp + BitVec.ofNat 64 slot.offset)).toNat) :
    out.mem.cells p = s.mem.cells p := by
  let prepared := runDecoded (planAt i).prepare s
  have args : (planAt i).arguments s prepared := ((planAt i).prepare_effect s).1
  rw [run.first] at args
  obtain ⟨⟨arg0, arg1⟩, _⟩ := args
  have leftAddress : (swapPrepared i s).readReg64 .x0 = s.sp + BitVec.ofNat 64 left.offset :=
    ((callee_registers i prepared).2.1).trans arg0
  have rightAddress : (swapPrepared i s).readReg64 .x1 = s.sp + BitVec.ofNat 64 right.offset :=
    ((callee_registers i prepared).2.2.1).trans arg1
  have noLeft : ¬(Crypto.X25519Cswap.fieldRegion ((swapPrepared i s).readReg64 .x0)).Contains p := by
    rw [leftAddress]
    exact outside_slot_delta p s.sp left (outside left)
  have noRight : ¬(Crypto.X25519Cswap.fieldRegion ((swapPrepared i s).readReg64 .x1)).Contains p := by
    rw [rightAddress]
    exact outside_slot_delta p s.sp right (outside right)
  exact (run.effect.frame p noLeft noRight).trans
    (congrArg (fun mem : Arm64.Memory => mem.cells p) (swapPrepared_memory i s))

theorem WorkCalls.slot_frame {base : BitVec 64} {s out : Arm64.State} {i n : Nat}
    (calls : WorkCalls base i n s out) (p : BitVec 64)
    (outside : ∀ slot : Slot, 32 ≤ (p - (s.sp + BitVec.ofNat 64 slot.offset)).toNat)
    (scratchOut : 64 ≤ (p - (s.sp - 64#64)).toNat) : out.mem.cells p = s.mem.cells p := by
  induction calls with
  | nil => rfl
  | cons _ first _ ih =>
    obtain ⟨_, _, _, _, _, effect, _⟩ := first.lowered
    exact (ih (by simpa only [effect.sp] using outside) (by simpa only [effect.sp] using scratchOut)).trans
      (effect.cells p (outside _) scratchOut)

end Crypto.X25519.Ladder.ARM64
