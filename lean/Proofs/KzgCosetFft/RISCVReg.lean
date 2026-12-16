import Proofs.KzgCosetFft.RISCVBridge
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 2000
namespace Crypto.Kzg.CosetFft.RISCV64
open Crypto.Kzg.Fft (Request Canonical)

open Crypto.RISCV64 (CPU Addr Reg BorrowAgreement reg_put reg_advance)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc enteredFrame_reg enteredFrame_sp)
open Crypto.X25519.Invert.RISCV64 (observations)

theorem framed_arg (s : CPU) (r : Reg) (ne : r ≠ 2#5) : (framed 0 s).reg r = s.reg r := by
  rw [(entered_frame_matches s).1]
  exact enteredFrame_reg .key _ _ ne

def prologue (s : CPU) := observations enterFragment s

variable {base : Addr} {s u out : CPU} {c : Invocation base s} {env : Environment base s}

structure Copies (s u : CPU) : Prop where
  vals : u.reg 9#5 = s.reg 10#5
  count : u.reg 18#5 = s.reg 11#5
  roots : u.reg 19#5 = s.reg 12#5
  flag : u.reg 20#5 = s.reg 13#5

def Gate (base : Addr) (s u : CPU) (sh : Bool) :=
  if sh then ShiftEntry base s u else Handoff base s u

structure Prepared (base : Addr) (s u : CPU) (sh : Bool) : Prop where
  stable : Stable base s u
  copies : Copies s u
  gate : Gate base s u sh

def initialTrace (base : Addr) (s : CPU) :=
  prologue s ++ if backward s then inverseTrace base else forwardTrace base

def secondTrace (base : Addr) (s : CPU) :=
  if backward s then scaleTrace base else transformTrace base

theorem dispatch (c : Invocation base s) (env : Environment base s) :
    ∃ n u, Step env 0 env.machine s (prologue s) n u ∧
      Stable base s u ∧ Copies s u ∧ SameData (args s) s.mem u.mem ∧
      u.pc = base + (if backward s then 70#64 else 44#64) ∧

      Fft.RISCV64.request u (degree s) (backward s) = args s := by

  obtain ⟨n,out,run,agree,grants⟩ :=
    move c env 0 env.board env.initial (fun _ _ => rfl) c.first c.first_access
  have regs := project agree
  have sp : (framed 0 s).reg 2#5 = s.reg 2#5 - 112#64 := by
    rw [(entered_frame_matches s).1,enteredFrame_sp];rfl
  have pc : (framed 0 s).pc = base + 28#64 := by rw [(entered_frame_matches s).1,enteredFrame_pc,c.pc]
  refine ⟨_,out,run,⟨?_,?_,?_,?_,?_,grants⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simp (config := {decide := true}) [regs,dispatched,saved,reg_put,reg_advance,sp]
  · simp (config := {decide := true}) [regs,dispatched,saved,reg_put,reg_advance,framed_arg]
  · simp (config := {decide := true}) [regs,dispatched,saved,reg_put,reg_advance,framed_arg]
  · exact fun p hit => (agree.memory p (.inr (.inl (c.saves_inside p hit)))).symm
  · exact fun p hit => (agree.memory p (.inl hit)).symm.trans (c.outside (fun q => c.stackFixed _ q hit))
  · simp (config := {decide := true}) [regs,dispatched,saved,reg_put,reg_advance]
  · simp (config := {decide := true}) [regs,dispatched,saved,reg_put,reg_advance]
  · simp (config := {decide := true}) [regs,dispatched,saved,reg_put,reg_advance]
  · simp (config := {decide := true}) [regs,dispatched,saved,reg_put,reg_advance]
  · exact fun p hit => (agree.memory p (.inr (.inr hit))).symm.trans (c.outside (fun q => c.stackPoly p ⟨q,hit⟩))
  · rw [← agree.pc]
    unfold dispatched saved
    cases backward s <;> simp [CPU.advance,CPU.put,pc,BitVec.add_assoc]
  · simp (config := {decide := true}) [args,Fft.RISCV64.request,regs,dispatched,saved,reg_put,reg_advance,framed_arg]

private theorem changed_pc_reg (t : CPU) (pc : Addr) (r : Reg) :
    ({t with pc := pc} : CPU).reg r = t.reg r := rfl
private theorem changed_pc_mem (t : CPU) (pc : Addr) : ({t with pc := pc} : CPU).mem = t.mem := rfl
private theorem put_mem (t : CPU) (r : Reg) (v : Addr) : (t.put r v).mem = t.mem := rfl
private theorem advance_mem (t : CPU) (n : Nat) : (t.advance n).mem = t.mem := rfl

theorem forward_register (base : Addr) (u : CPU) (r : Reg) :
    (forwardEntry base u).reg r = ((firstShiftReady base u).put 1#5 (base + 56#64)).reg r := by
  unfold forwardEntry
  exact changed_pc_reg ((firstShiftReady base u).put 1#5 (base + 56#64)) (shiftBase base) r

theorem forward_carry (c : Invocation base s) (h : Stable base s u)
    (agree : BorrowAgreement (scope base s).protected (forwardEntry base u) out)
    (grants : Grants base s u out) : Stable base s out ∧ SameData (args s) u.mem out.mem := by
  refine Stable.through (v := forwardEntry base u) h c agree grants ?_ ?_ ?_ ?_
  · simp (config := {decide := true}) only [forward_register,firstShiftReady,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [forward_register,firstShiftReady,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [forward_register,firstShiftReady,reg_put,reg_advance,if_false,if_true]
  · unfold forwardEntry
    refine (changed_pc_mem ((firstShiftReady base u).put 1#5 (base + 56#64)) (shiftBase base)).trans ?_
    simp only [firstShiftReady,put_mem,advance_mem]

theorem inverse_register (base : Addr) (u : CPU) (r : Reg) :
    (inverseEntry base u).reg r = (u.put 1#5 (base + 74#64)).reg r := by
  unfold inverseEntry
  exact changed_pc_reg (u.put 1#5 (base + 74#64)) (fftBase base) r

theorem inverse_carry (c : Invocation base s) (h : Stable base s u)
    (agree : BorrowAgreement (scope base s).protected (inverseEntry base u) out)
    (grants : Grants base s u out) : Stable base s out ∧ SameData (args s) u.mem out.mem := by
  refine Stable.through (v := inverseEntry base u) h c agree grants ?_ ?_ ?_ ?_
  · simp (config := {decide := true}) only [inverse_register,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [inverse_register,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [inverse_register,reg_put,reg_advance,if_false,if_true]
  · unfold inverseEntry
    refine (changed_pc_mem (u.put 1#5 (base + 74#64)) (fftBase base)).trans ?_
    simp only [put_mem,advance_mem]

theorem transform_register (base : Addr) (u : CPU) (r : Reg) :
    (transformEntry base u).reg r = ((secondFftReady base u).put 1#5 (base + 68#64)).reg r := by
  unfold transformEntry
  exact changed_pc_reg ((secondFftReady base u).put 1#5 (base + 68#64)) (fftBase base) r

theorem transform_carry (c : Invocation base s) (h : Stable base s u)
    (agree : BorrowAgreement (scope base s).protected (transformEntry base u) out)
    (grants : Grants base s u out) : Stable base s out ∧ SameData (args s) u.mem out.mem := by
  refine Stable.through (v := transformEntry base u) h c agree grants ?_ ?_ ?_ ?_
  · simp (config := {decide := true}) only [transform_register,secondFftReady,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [transform_register,secondFftReady,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [transform_register,secondFftReady,reg_put,reg_advance,if_false,if_true]
  · unfold transformEntry
    refine (changed_pc_mem ((secondFftReady base u).put 1#5 (base + 68#64)) (fftBase base)).trans ?_
    simp only [secondFftReady,put_mem,advance_mem]

theorem scale_register (base : Addr) (u : CPU) (r : Reg) :
    (scaleEntry base u).reg r = ((secondShiftReady base u).put 1#5 (base + 90#64)).reg r := by
  unfold scaleEntry
  exact changed_pc_reg ((secondShiftReady base u).put 1#5 (base + 90#64)) (shiftBase base) r

theorem scale_carry (c : Invocation base s) (h : Stable base s u)
    (agree : BorrowAgreement (scope base s).protected (scaleEntry base u) out)
    (grants : Grants base s u out) : Stable base s out ∧ SameData (args s) u.mem out.mem := by
  refine Stable.through (v := scaleEntry base u) h c agree grants ?_ ?_ ?_ ?_
  · simp (config := {decide := true}) only [scale_register,secondShiftReady,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [scale_register,secondShiftReady,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [scale_register,secondShiftReady,reg_put,reg_advance,if_false,if_true]
  · unfold scaleEntry
    refine (changed_pc_mem ((secondShiftReady base u).put 1#5 (base + 90#64)) (shiftBase base)).trans ?_
    simp only [secondShiftReady,put_mem,advance_mem]

end Crypto.Kzg.CosetFft.RISCV64
