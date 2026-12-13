import Proofs.KzgValidateG1.RISCVFinish

set_option maxRecDepth 21000
set_option maxHeartbeats 2500000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)
open Crypto.BlsKeyValidatePoint.RISCV64 (native_agree_reg)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (words_agree)
open Crypto.Poly1305.RISCV64 (savedBase)

structure Routed (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + (if isInfinity (callerBytes s) then 108#64 else 228#64)
  stack : t.reg 2#5 = savedBase s
  input : t.reg 9#5 = s.reg 10#5
  output : t.reg 18#5 = s.reg 11#5
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5
  saved : Saved s t

theorem route_scheduled {base : Addr} {s : CPU} {m : Machine} {env : MemorySchedule (scopeAt base s).protected}
    (r : Resources base s) (pc : s.pc = base) (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ f t, WrapperPath (scopeAt base s) env 0 m s (routeTrace base s) f t ∧ Routed base s t := by
  obtain ⟨target,plan,frame,control⟩ := route_plan r pc
  obtain ⟨f,t,path,agree⟩ := run_plan (env := env) (tick := 0) plan (r.scheduleCode fun _ _ => rfl)
    (BorrowAgreement.refl _ _) r.ram board view
  have cap := capture_effect s
  exact ⟨f,t,path,⟨agree.pc.symm.trans control, (native_agree_reg agree _).trans (frame.stack.trans cap.stack),
    (native_agree_reg agree _).trans (frame.input.trans cap.input), (native_agree_reg agree _).trans (frame.output.trans cap.output),
    (native_agree_reg agree _).trans (frame.globalPointer.trans cap.gp),
    (native_agree_reg agree _).trans (frame.threadPointer.trans cap.tp),
    fun p held => (agree.memory p (.inr (.inl (saved_inside r held)))).symm.trans (saved_route frame p held)⟩⟩

theorem caller_code_frame {base : Addr} {s t : CPU} {r : Resources base s}
    {env : MemorySchedule (scopeAt base s).protected} {tick : Nat} {m n : Machine} {es : List Event}
    (path : WrapperPath (scopeAt base s) env tick m s es n t) :
    ∀ p, (wrapperArea base).Contains p → t.mem.cells p = s.mem.cells p := by
  intro p held
  have share : (scopeAt base s).shared p := .inl (.inl held)
  exact path.frame p (.inl share) (fun wrote => r.separated p wrote share)

theorem delegate_arrival {base : Addr} {s t : CPU} (pc : t.pc = base + 228#64) (f : Routed base s t) :
    Arrival base s (runDecoded delegate t) := by
  have entered (w : CPU) : t.reg 9#5 = w.reg 10#5 →
      t.reg 18#5 = w.reg 11#5 → t.reg 2#5 = w.reg 2#5 - 112#64 →
      Arrival base w (runDecoded delegate t) := by
    intro inp out sp
    simp (config := {decide := true}) [delegate, runDecoded, Crypto.BlsFp6Mul.RISCV64.move,
      Crypto.BlsG1InSubgroup.RISCV64.linkedCall, Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
    constructor <;> simp (config := {decide := true}) [pc, pointBase, Image.riscvPointDelta,
      BitVec.add_assoc, CPU.reg, CPU.put, CPU.advance]
    · exact sp
    · exact inp
    · exact out
    · exact out
  exact entered s f.input f.output f.stack

theorem entered_scheduled {base : Addr} {s u : CPU} {m n : Machine} {env : MemorySchedule (scopeAt base s).protected}
    (r : Resources base s) (routed : Routed base s u)
    (front : WrapperPath (scopeAt base s) env 0 m s (routeTrace base s) n u)
    (no : ¬isInfinity (callerBytes s)) (board : ScalarBoard m) :
    ∃ k v,
      WrapperPath (scopeAt base s) env 0 m s (routeTrace base s ++ callTrace base) k v ∧
      Arrival base s v ∧ Saved s v ∧ v.reg 3#5 = s.reg 3#5 ∧ v.reg 4#5 = s.reg 4#5 := by
  have code := caller_code_frame (r := r) front
  have pc : u.pc = base + 228#64 := by rw [routed.pc, if_neg no]
  have ready := ready_after r code front.run.grants
  have plan := delegate_plan ready pc
  obtain ⟨f,w,leg,agree⟩ := run_plan (env := env) (tick := (routeTrace base s).length)
    plan (r.scheduleCode code) (BorrowAgreement.refl _ _) r.ram (board.of_system front.system) front.state
  have spec := delegate_arrival pc routed
  have arrived : Arrival base s w :=
    ⟨agree.pc.symm.trans spec.pc, (native_agree_reg agree _).trans spec.link,
      (native_agree_reg agree _).trans spec.stack, (native_agree_reg agree _).trans spec.input,
      (native_agree_reg agree _).trans spec.target, (native_agree_reg agree _).trans spec.destination⟩
  have keep (reg : Crypto.RISCV64.Reg)
      (none : ∀ op ∈ delegate, Crypto.AES128CTR.RISCV64.Op.registerTarget op ≠ some reg) :
      w.reg reg = u.reg reg :=
    (native_agree_reg agree _).trans (Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ none)
  have changed : (runDecoded delegate u).mem = u.mem := by
    simp (config := {decide := true}) [delegate, runDecoded, Crypto.BlsFp6Mul.RISCV64.move,
      Crypto.BlsG1InSubgroup.RISCV64.linkedCall, Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  have joined : WrapperPath (scopeAt base s) env 0 m s (routeTrace base s ++ callTrace base) f w :=
    ⟨front.run.append (by simpa only [Nat.zero_add] using leg.run), leg.state,
      front.system.trans leg.system, by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact front.owned e h
        · exact leg.owned e h⟩
  exact ⟨f,w,joined,arrived,
    fun p h => (agree.memory p (.inr (.inl (saved_inside r h)))).symm.trans
      ((congrArg (·.cells p) changed).trans (routed.saved p h)),
    (keep 3#5 (by decide +kernel)).trans routed.gp, (keep 4#5 (by decide +kernel)).trans routed.tp⟩

end Crypto.KzgValidateG1.RISCV64
